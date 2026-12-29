import MathLibrary.InformationTheory.BlockCoding.Converse.Bounds
import MathLibrary.InformationTheory.RateDistortion.Binary.Optimality

/-!
# Integer index bounds for a short fair binary block
-/

open scoped ENNReal NNReal

namespace MathLibrary.InformationTheory.BlockCoding

open RateDistortion

noncomputable section

def fairHammingRate (D : ℝ) : ℝ := (rateDistortion fairCoin hamming D).toReal

theorem fairHammingRate_formula {D : ℝ} (h0 : 0 ≤ D) (hD : D ≤ 1 / 2) :
    fairHammingRate D = 1 - binaryEntropyBits D := by
  have hp : (1 / 2 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_one]; norm_num
  have hhalf : (((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num
  have hthreshold : binaryThreshold (((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num [binaryThreshold]
  have h := (binary_hamming_rate_distortion (1 / 2) hp h0).2.2
  rw [if_pos (hD.trans_eq hthreshold.symm), hhalf] at h
  have hh : binaryEntropyBits (1 / 2) = 1 := by
    rw [binaryEntropyBits, one_div, Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']
  rw [hh] at h
  exact h

theorem fair_eighth_rate_eq : fairHammingRate (1 / 8) = (7 / 8) * Real.logb 2 7 - 2 := by
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [fairHammingRate_formula (by norm_num) (by norm_num), binaryEntropyBits,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num]
  simp only [Real.negMulLog, Real.logb]
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (8 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (7 : ℝ) ≠ 0) (by norm_num : (8 : ℝ) ≠ 0),
    Real.log_one, h8]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  ring

private theorem ten_symbol_log_bounds :
    Real.logb 2 23 < 10 * fairHammingRate (1 / 8) ∧
      10 * fairHammingRate (1 / 8) ≤ Real.logb 2 24 := by
  have h₀ : (23 : ℝ) ^ 4 * 2 ^ 80 < 7 ^ 35 := by
    exact_mod_cast (show (23 : ℕ) ^ 4 * 2 ^ 80 < 7 ^ 35 by decide)
  have h₁ : (7 : ℝ) ^ 35 ≤ 24 ^ 4 * 2 ^ 80 := by
    exact_mod_cast (show (7 : ℕ) ^ 35 ≤ 24 ^ 4 * 2 ^ 80 by decide)
  have hlog₂ : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hleft := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h₀
  have hright := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h₁
  rw [Real.logb_mul (by positivity : (23 : ℝ) ^ 4 ≠ 0) (by positivity : (2 : ℝ) ^ 80 ≠ 0)] at hleft
  rw [Real.logb_mul (by positivity : (24 : ℝ) ^ 4 ≠ 0) (by positivity : (2 : ℝ) ^ 80 ≠ 0)] at hright
  simp only [Real.logb_pow, hlog₂, mul_one] at hleft hright
  norm_num at hleft hright
  rw [fair_eighth_rate_eq]
  constructor <;> linarith

theorem ten_symbol_ceiling : ⌈(2 : ℝ) ^ (10 * fairHammingRate (1 / 8))⌉₊ = 24 := by
  apply (Nat.ceil_eq_iff (by decide : (24 : ℕ) ≠ 0)).mpr
  have hl := (Real.logb_lt_iff_lt_rpow (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 23)).mp
    ten_symbol_log_bounds.1
  exact ⟨by exact_mod_cast hl,
    (Real.le_logb_iff_rpow_le (b := 2) (by norm_num) (by norm_num)).mp ten_symbol_log_bounds.2⟩

set_option exponentiation.threshold 5200 in
theorem fair_eighth_rate_rounds :
    (456435 / 1000000 : ℝ) < fairHammingRate (1 / 8) ∧
      fairHammingRate (1 / 8) < (456445 / 1000000 : ℝ) := by
  have h₀ : (2 : ℝ) ^ 5115 < 7 ^ 1822 := by
    exact_mod_cast (show (2 : ℕ) ^ 5115 < 7 ^ 1822 by decide)
  have h₁ : (7 : ℝ) ^ 353 < 2 ^ 991 := by
    exact_mod_cast (show (7 : ℕ) ^ 353 < 2 ^ 991 by decide)
  have hl := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h₀
  have hr := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h₁
  have hlog₂ : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  simp only [Real.logb_pow, hlog₂, mul_one] at hl hr
  norm_num at hl hr
  rw [fair_eighth_rate_eq]
  constructor <;> linarith

/-- Math Workspace anchor: #h-67b3521f14cda308

Any length-ten fair binary block code meeting distortion 1/8 has at least
24 template indices. The resulting integer indexing lower bound is five bits.
-/
theorem ten_symbol_index_budget {M : ℕ} (C : Code Bool Bool 10 M)
    (hD : C.expectedDistortion fairCoin hamming ≤ 1 / 8) :
    24 ≤ M ∧ (∀ bits : ℕ, M ≤ 2 ^ bits → 5 ≤ bits) ∧ Nat.clog 2 24 = 5 := by
  have h := (finite_block_converse_budget C fairCoin hamming (by decide) hD).2
  change fairHammingRate (1 / 8) ≤ Real.logb 2 M / 10 at h
  have hlog := (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mp h
  have hM : 24 ≤ M := by
    by_contra! hm
    have hp : 0 < (M : ℝ) := by exact_mod_cast C.index_count_pos fairCoin
    have h23 : (M : ℝ) ≤ 23 := by exact_mod_cast (show M ≤ 23 by omega)
    have hs := Real.logb_le_logb_of_le (b := 2) (by norm_num) hp h23
    linarith [ten_symbol_log_bounds.1]
  have h5 : Nat.clog 2 24 = 5 := by decide
  refine ⟨hM, ?_, h5⟩
  intro bits hbits
  rw [← h5]
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : ℕ))).mpr (hM.trans hbits)

end

end MathLibrary.InformationTheory.BlockCoding
