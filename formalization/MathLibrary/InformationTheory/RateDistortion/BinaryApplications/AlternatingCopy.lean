import MathLibrary.InformationTheory.RateDistortion.Binary.Optimality
import MathLibrary.InformationTheory.FiniteBernoulliSample

/-!
# Directly storing every other bit of a fair source
-/

open MeasureTheory
open scoped BigOperators NNReal

namespace MathLibrary.InformationTheory.RateDistortion

noncomputable section

local instance pairedRecordMeasurable (n : ℕ) : MeasurableSpace (Fin n → Bool × Bool) := ⊤

/-- One stored bit per pair, namely the copied first bit. -/
def alternatingEncode {n : ℕ} (x : Fin n → Bool × Bool) : Fin n → Bool := fun i => (x i).1

/-- A copied position is reproduced faithfully and the other position as zero. -/
def alternatingDecode {n : ℕ} (bits : Fin n → Bool) : Fin n → Bool × Bool := fun i => (bits i, false)

def pairedBlockDistortion {n : ℕ} (x y : Fin n → Bool × Bool) : ℝ :=
  (∑ i, (hamming (x i).1 (y i).1 + hamming (x i).2 (y i).2)) / (2 * (n : ℝ))

theorem alternating_direct_rate {n : ℕ} (hn : 0 < n) (x : Fin n → Bool × Bool) :
    ((List.ofFn (alternatingEncode x)).length : ℝ) / (2 * (n : ℝ)) = 1 / 2 := by
  rw [List.length_ofFn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private theorem alternating_error_count {n : ℕ} (x : Fin n → Bool × Bool) :
    pairedBlockDistortion x (alternatingDecode (alternatingEncode x)) =
      (bernoulliSuccesses (fun i => (x i).2) : ℝ) / (2 * (n : ℝ)) := by
  rw [pairedBlockDistortion, bernoulliSuccesses_cast]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [alternatingDecode, alternatingEncode, hamming]
  cases (x i).2 <;> simp

/-- Fair discarded bits suffice for the distortion calculation. In particular
it applies to a block of independent bits from the fair binary source. -/
theorem alternating_expected_distortion {n : ℕ} (hn : 0 < n) (μ : PMF (Fin n → Bool × Bool))
    (hf : ∀ i : Fin n, μ.map (fun x => (x i).2) = fairCoin) :
    (∫ x, pairedBlockDistortion x (alternatingDecode (alternatingEncode x)) ∂μ.toMeasure) = 1 / 4 := by
  have hhalf : (1 / 2 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_one]; norm_num
  have hMean := bernoulliSuccesses_mean n (1 / 2) hhalf μ (fun i x => (x i).2) (fun i => hf i)
  change (∫ x, (bernoulliSuccesses (fun i : Fin n => (x i).2) : ℝ) ∂μ.toMeasure) =
    (n : ℝ) * (((1 / 2 : ℝ≥0) : ℝ)) at hMean
  simp_rw [alternating_error_count]
  rw [integral_div, hMean]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  norm_num
  field_simp
  norm_num

private theorem fair_quarter_rate :
    (rateDistortion fairCoin hamming (1 / 4)).toReal = 1 - binaryEntropyBits (1 / 4) := by
  have hhalf : (1 / 2 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_one]; norm_num
  have hD : (1 / 4 : ℝ) ≤ binaryThreshold (((1 / 2 : ℝ≥0) : ℝ)) := by norm_num [binaryThreshold]
  have h := (binary_hamming_rate_distortion (1 / 2) hhalf (by norm_num : (0 : ℝ) ≤ 1 / 4)).2.2
  rw [if_pos hD] at h
  have hEntropy : binaryEntropyBits (((1 / 2 : ℝ≥0) : ℝ)) = 1 := by
    rw [binaryEntropyBits, show (((1 / 2 : ℝ≥0) : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
      Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']
  rw [hEntropy] at h
  exact h

private theorem binaryEntropyBits_quarter_eq_biasedEntropy : binaryEntropyBits (1 / 4) = entropy biasedCoin := by
  rw [biasedCoin, entropy_bernoulli]
  change binaryEntropyBits (1 / 4) = binaryEntropyBits (((3 / 4 : ℝ≥0) : ℝ))
  have h : (1 / 4 : ℝ) = 1 - (((3 / 4 : ℝ≥0) : ℝ)) := by norm_num
  rw [h, binaryEntropyBits, Real.binEntropy_one_sub]
  rfl

/-- Math Workspace anchor: #h-679d9a1d2b29b1cc

At distortion 1/4 the fair source rate is about 0.189 bits. The explicit
paired copy scheme meets that distortion at a direct storage rate of 1/2.
-/
theorem fair_binary_alternating_copy {n : ℕ} (hn : 0 < n) (μ : PMF (Fin n → Bool × Bool))
    (hf : ∀ i : Fin n, μ.map (fun x => (x i).2) = fairCoin) :
    (rateDistortion fairCoin hamming (1 / 4)).toReal = 1 - binaryEntropyBits (1 / 4) ∧
    (1885 / 10000 : ℝ) < (rateDistortion fairCoin hamming (1 / 4)).toReal ∧
    (rateDistortion fairCoin hamming (1 / 4)).toReal < (1895 / 10000 : ℝ) ∧
    (rateDistortion fairCoin hamming (1 / 4)).toReal < 1 / 2 ∧
    (∀ x : Fin n → Bool × Bool, ((List.ofFn (alternatingEncode x)).length : ℝ) / (2 * (n : ℝ)) = 1 / 2) ∧
    (∫ x, pairedBlockDistortion x (alternatingDecode (alternatingEncode x)) ∂μ.toMeasure) = 1 / 4 := by
  have h : (rateDistortion fairCoin hamming (1 / 4)).toReal = 1 - entropy biasedCoin :=
    fair_quarter_rate.trans (by rw [binaryEntropyBits_quarter_eq_biasedEntropy])
  obtain ⟨hlo, hhi⟩ := binary_coin_entropies.2.2.2
  refine ⟨fair_quarter_rate, ?_, ?_, ?_, alternating_direct_rate hn, alternating_expected_distortion hn μ hf⟩
  · linarith
  · linarith
  · linarith

end

end MathLibrary.InformationTheory.RateDistortion
