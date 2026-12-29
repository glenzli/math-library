import MathLibrary.InformationTheory.RateDistortion.Binary.ErrorModel
import MathLibrary.InformationTheory.RateDistortion.Finite.Optimization

/-!
# The binary Hamming rate-distortion function
-/

open Set
open scoped BigOperators ENNReal NNReal

namespace MathLibrary.InformationTheory.RateDistortion

noncomputable section

def binaryThreshold (p : ℝ) : ℝ := min p (1 - p)

def binaryRateDistortion (p : ℝ≥0) (hp : p ≤ 1) (D : ℝ) : ℝ≥0∞ :=
  rateDistortion (PMF.bernoulli p hp) hamming D

private theorem constantDistortion_hamming (P : PMF Bool) (y : Bool) :
    constantDistortion P hamming y = (P (!y)).toReal := by
  cases y <;> simp [constantDistortion, hamming]

theorem zeroRateBudget_binary (p : ℝ≥0) (hp : p ≤ 1) :
    zeroRateBudget (PMF.bernoulli p hp) hamming = binaryThreshold p := by
  let P := PMF.bernoulli p hp
  have ht : (P true).toReal = p := bernoulli_true_mass p hp
  have hf : (P false).toReal = 1 - (p : ℝ) := by rw [bool_false_mass, ht]
  have h₀ : constantDistortion P hamming false = p := by rw [constantDistortion_hamming]; exact ht
  have h₁ : constantDistortion P hamming true = 1 - (p : ℝ) := by rw [constantDistortion_hamming]; exact hf
  change zeroRateBudget P hamming = min (p : ℝ) (1 - (p : ℝ))
  apply le_antisymm
  · exact le_min ((zeroRateBudget_le P hamming false).trans_eq h₀)
      ((zeroRateBudget_le P hamming true).trans_eq h₁)
  · unfold zeroRateBudget
    apply Finset.le_inf'
    intro y _
    cases y
    · rw [h₀]
      exact min_le_left _ _
    · rw [h₁]
      exact min_le_right _ _

theorem binary_rate_eq_zero_iff (p : ℝ≥0) (hp : p ≤ 1) (D : ℝ) :
    binaryRateDistortion p hp D = 0 ↔ binaryThreshold p ≤ D := by
  rw [binaryRateDistortion, rateDistortion_eq_zero_iff, zeroRateBudget_binary]

private theorem threshold_le_half (p : ℝ) : binaryThreshold p ≤ 1 / 2 := by
  rcases le_or_gt p (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

private theorem threshold_nonneg (p : ℝ≥0) (hp : p ≤ 1) : 0 ≤ binaryThreshold p :=
  le_min (NNReal.coe_nonneg p) (sub_nonneg.mpr (by exact_mod_cast hp))

theorem binaryEntropyBits_threshold (p : ℝ) :
    binaryEntropyBits (binaryThreshold p) = binaryEntropyBits p := by
  unfold binaryThreshold
  by_cases h : p ≤ 1 - p
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h)), binaryEntropyBits, Real.binEntropy_one_sub]
    rfl

theorem binaryEntropyBits_sub_nonneg (p : ℝ≥0) (hp : p ≤ 1) {D : ℝ}
    (hD₀ : 0 ≤ D) (hD : D ≤ binaryThreshold p) : 0 ≤ binaryEntropyBits p - binaryEntropyBits D := by
  rw [← binaryEntropyBits_threshold (p : ℝ)]
  exact sub_nonneg.mpr (binaryEntropyBits_strictMonoOn.monotoneOn
    ⟨hD₀, hD.trans (threshold_le_half _)⟩
    ⟨threshold_nonneg p hp, threshold_le_half _⟩ hD)

theorem hamming_distortion_nonneg (J : PMF (Bool × Bool)) : 0 ≤ jointDistortion hamming J := by
  rw [hamming_distortion_error]
  exact ENNReal.toReal_nonneg

/-- A source-compatible backward construction with the book's reproduction
parameter, the actual distortion D, and mutual information h₂(p)−h₂(D). -/
theorem binary_backward_attainment (p : ℝ≥0) (hp : p ≤ 1) {D : ℝ}
    (hD₀ : 0 ≤ D) (hD : D ≤ binaryThreshold p) (hDhalf : D < 1 / 2) :
    ∃ J : PMF (Bool × Bool), J.map Prod.fst = PMF.bernoulli p hp ∧
      (J.map Prod.snd true).toReal = ((p : ℝ) - D) / (1 - 2 * D) ∧
      jointDistortion hamming J = D ∧
      mutualInformation J = binaryEntropyBits p - binaryEntropyBits D := by
  have hden : 0 < 1 - 2 * D := by linarith
  have hp₀ : D ≤ (p : ℝ) := hD.trans (min_le_left _ _)
  have hp₁ : D ≤ 1 - (p : ℝ) := hD.trans (min_le_right _ _)
  let q : ℝ≥0 := ⟨((p : ℝ) - D) / (1 - 2 * D), div_nonneg (sub_nonneg.mpr hp₀) hden.le⟩
  let t : ℝ≥0 := ⟨D, hD₀⟩
  have hq : q ≤ 1 := by
    apply NNReal.coe_le_one.mp
    change ((p : ℝ) - D) / (1 - 2 * D) ≤ 1
    exact (div_le_iff₀ hden).mpr (by linarith)
  have ht : t ≤ 1 := by
    apply NNReal.coe_le_one.mp
    change D ≤ 1
    linarith
  let Y := PMF.bernoulli q hq
  let E := PMF.bernoulli t ht
  let J := backwardBinaryJoint Y E
  have hf : J.map Prod.fst = PMF.bernoulli p hp := by
    apply bool_pmf_ext_true
    change ((backwardBinaryJoint Y E).map Prod.fst true).toReal = _
    rw [backwardBinaryJoint_input_mass]
    change (PMF.bernoulli t ht true).toReal + (PMF.bernoulli q hq true).toReal *
      (1 - 2 * (PMF.bernoulli t ht true).toReal) = _
    rw [bernoulli_true_mass, bernoulli_true_mass, bernoulli_true_mass]
    change D + (((p : ℝ) - D) / (1 - 2 * D)) * (1 - 2 * D) = p
    rw [div_mul_cancel₀ _ hden.ne']
    ring
  have hy : (J.map Prod.snd true).toReal = ((p : ℝ) - D) / (1 - 2 * D) := by
    change ((backwardBinaryJoint Y E).map Prod.snd true).toReal = _
    rw [backwardBinaryJoint_reproduction]
    exact bernoulli_true_mass q hq
  have hd : jointDistortion hamming J = D := by
    change jointDistortion hamming (backwardBinaryJoint Y E) = D
    rw [backwardBinaryJoint_distortion]
    exact bernoulli_true_mass t ht
  refine ⟨J, hf, hy, hd, ?_⟩
  change mutualInformation (backwardBinaryJoint Y E) = _
  rw [backwardBinaryJoint_information]
  change entropy (J.map Prod.fst) - entropy (PMF.bernoulli t ht) = _
  rw [hf, entropy_bernoulli hp, entropy_bernoulli ht]
  rfl

theorem binary_rateDistortion_low (p : ℝ≥0) (hp : p ≤ 1) {D : ℝ}
    (hD₀ : 0 ≤ D) (hD : D ≤ binaryThreshold p) :
    binaryRateDistortion p hp D = ENNReal.ofReal (binaryEntropyBits p - binaryEntropyBits D) := by
  have hhalf := hD.trans (threshold_le_half (p : ℝ))
  by_cases heq : D = 1 / 2
  · have hpD : (p : ℝ) = D := by
      have h₁ := hD.trans (min_le_left (p : ℝ) (1 - (p : ℝ)))
      have h₂ := hD.trans (min_le_right (p : ℝ) (1 - (p : ℝ)))
      linarith
    have hhi : binaryThreshold p ≤ D := (min_le_left _ _).trans_eq hpD
    rw [(binary_rate_eq_zero_iff p hp D).mpr hhi, hpD, sub_self, ENNReal.ofReal_zero]
  · obtain ⟨J, hj, _, hdist, hI⟩ :=
      binary_backward_attainment p hp hD₀ hD (lt_of_le_of_ne hhalf heq)
    let W := rowsOfJoint J
    have hJ : channelJoint (PMF.bernoulli p hp) W = J := by
      rw [← hj]
      exact channelJoint_rowsOfJoint J
    have hW : channelDistortion (PMF.bernoulli p hp) hamming W ≤ D := by
      rw [channelDistortion, hJ, hdist]
    rw [binaryRateDistortion, rateDistortion_eq_of_optimal _ _ W hW, hJ, hI]
    intro V hV
    let K := channelJoint (PMF.bernoulli p hp) V
    have hK : jointDistortion hamming K ≤ D := hV
    have hmono := binaryEntropyBits_strictMonoOn.monotoneOn
      ⟨hamming_distortion_nonneg K, hK.trans hhalf⟩ ⟨hD₀, hhalf⟩ hK
    have hKInfo := binary_information_ge_entropy_sub_error K
    have hf : K.map Prod.fst = PMF.bernoulli p hp := channelJoint_fst _ _
    rw [hf, entropy_bernoulli hp] at hKInfo
    change mutualInformation (channelJoint (PMF.bernoulli p hp) W) ≤ mutualInformation K
    rw [hJ, hI]
    exact (sub_le_sub_left hmono _).trans hKInfo

/-- Math Workspace anchor: #h-a8868202cc385237

The rate equals the entropy difference on the lower distortion interval and
vanishes from the smaller source mass onward, including the fair endpoint.
-/
theorem binary_hamming_rate_distortion (p : ℝ≥0) (hp : p ≤ 1) {D : ℝ} (hD : 0 ≤ D) :
    (D ≤ binaryThreshold p →
      binaryRateDistortion p hp D = ENNReal.ofReal (binaryEntropyBits p - binaryEntropyBits D)) ∧
    (binaryThreshold p ≤ D → binaryRateDistortion p hp D = 0) ∧
    (binaryRateDistortion p hp D).toReal =
      if D ≤ binaryThreshold p then binaryEntropyBits p - binaryEntropyBits D else 0 := by
  refine ⟨binary_rateDistortion_low p hp hD, (binary_rate_eq_zero_iff p hp D).mpr, ?_⟩
  by_cases h : D ≤ binaryThreshold p
  · rw [if_pos h, binary_rateDistortion_low p hp hD h,
      ENNReal.toReal_ofReal (binaryEntropyBits_sub_nonneg p hp hD h)]
  · rw [if_neg h, (binary_rate_eq_zero_iff p hp D).mpr (le_of_lt (lt_of_not_ge h)), ENNReal.toReal_zero]

end

end MathLibrary.InformationTheory.RateDistortion
