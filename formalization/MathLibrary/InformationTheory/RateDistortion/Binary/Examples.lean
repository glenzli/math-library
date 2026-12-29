import MathLibrary.InformationTheory.RateDistortion.Binary.Optimality

/-!
# Backward and forward flip examples
-/

open scoped ENNReal NNReal

namespace MathLibrary.InformationTheory.RateDistortion

noncomputable section

private def fifthSource : PMF Bool :=
  PMF.bernoulli (1 / 5 : ℝ≥0) (by rw [← NNReal.coe_le_one]; norm_num)

private def tenthError : PMF Bool :=
  PMF.bernoulli (1 / 10 : ℝ≥0) (by rw [← NNReal.coe_le_one]; norm_num)

private def eighthReproduction : PMF Bool :=
  PMF.bernoulli (1 / 8 : ℝ≥0) (by rw [← NNReal.coe_le_one]; norm_num)

def fifthBackwardJoint : PMF (Bool × Bool) := backwardBinaryJoint eighthReproduction tenthError

private theorem fifth_input_true : (fifthBackwardJoint.map Prod.fst true).toReal = 1 / 5 := by
  rw [fifthBackwardJoint, backwardBinaryJoint_input_mass]
  norm_num [eighthReproduction, tenthError, bernoulli_true_mass]

private theorem fifth_input_false : (fifthBackwardJoint.map Prod.fst false).toReal = 4 / 5 := by
  rw [bool_false_mass, fifth_input_true]
  norm_num

private theorem fifth_output_true : (fifthBackwardJoint.map Prod.snd true).toReal = 1 / 8 := by
  norm_num [fifthBackwardJoint, backwardBinaryJoint_reproduction, eighthReproduction, bernoulli_true_mass]

private theorem fifth_distortion : jointDistortion hamming fifthBackwardJoint = 1 / 10 := by
  norm_num [fifthBackwardJoint, backwardBinaryJoint_distortion, tenthError, bernoulli_true_mass]

private theorem fifth_input : fifthBackwardJoint.map Prod.fst = fifthSource := by
  apply bool_pmf_ext_true
  rw [fifth_input_true]
  norm_num [fifthSource, bernoulli_true_mass]

private theorem fifth_information :
    mutualInformation fifthBackwardJoint = binaryEntropyBits (1 / 5) - binaryEntropyBits (1 / 10) := by
  have h : entropy (fifthBackwardJoint.map Prod.fst) - entropy tenthError =
      binaryEntropyBits (1 / 5) - binaryEntropyBits (1 / 10) := by
    rw [entropy_bool_true_mass (fifthBackwardJoint.map Prod.fst), fifth_input_true]
    norm_num [tenthError, entropy_bool_true_mass, bernoulli_true_mass]
  rw [fifthBackwardJoint, backwardBinaryJoint_information]
  exact h

private theorem fifth_rate :
    rateDistortion fifthSource hamming (1 / 10) = ENNReal.ofReal (mutualInformation fifthBackwardJoint) := by
  rw [fifth_information]
  change binaryRateDistortion (1 / 5 : ℝ≥0) _ (1 / 10) = _
  have hD : (1 / 10 : ℝ) ≤ binaryThreshold ((1 / 5 : ℝ≥0) : ℝ) := by norm_num [binaryThreshold]
  simpa using binary_rateDistortion_low (1 / 5 : ℝ≥0) (by rw [← NNReal.coe_le_one]; norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) hD

theorem fifth_joint_cells :
    (fifthBackwardJoint (false, false)).toReal = 63 / 80 ∧
    (fifthBackwardJoint (false, true)).toReal = 1 / 80 ∧
    (fifthBackwardJoint (true, false)).toReal = 7 / 80 ∧
    (fifthBackwardJoint (true, true)).toReal = 9 / 80 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [fifthBackwardJoint, backwardBinaryJoint_mass, eighthReproduction, tenthError,
    PMF.bernoulli_apply, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_sub_def]

/-- Math Workspace anchor: #h-f32685f92869da4a

The optimal table for the biased source gives the stated four cells,
marginals, distortion, and the two forward conditional probabilities.
-/
theorem fifth_optimal_joint_and_rows :
    let J := fifthBackwardJoint
    let W := rowsOfJoint J
    (J (false, false)).toReal = 63 / 80 ∧
      (J (false, true)).toReal = 1 / 80 ∧
      (J (true, false)).toReal = 7 / 80 ∧
      (J (true, true)).toReal = 9 / 80 ∧
      (J.map Prod.fst true).toReal = 1 / 5 ∧
      (J.map Prod.snd true).toReal = 1 / 8 ∧
      jointDistortion hamming J = 1 / 10 ∧
      rateDistortion fifthSource hamming (1 / 10) = ENNReal.ofReal (mutualInformation J) ∧
      (W true true).toReal = 9 / 16 ∧ (W false true).toReal = 1 / 64 := by
  have hc := fifth_joint_cells
  have h₁ : fifthBackwardJoint.map Prod.fst true ≠ 0 := by
    intro h
    have hr := fifth_input_true
    rw [h, ENNReal.toReal_zero] at hr
    norm_num at hr
  have h₀ : fifthBackwardJoint.map Prod.fst false ≠ 0 := by
    intro h
    have hr := fifth_input_false
    rw [h, ENNReal.toReal_zero] at hr
    norm_num at hr
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, fifth_input_true, fifth_output_true, fifth_distortion, fifth_rate, ?_, ?_⟩
  · change (rowsOfJoint fifthBackwardJoint true true).toReal = _
    rw [rowsOfJoint, dif_pos h₁, conditionalRow_mass, ENNReal.toReal_div, hc.2.2.2, fifth_input_true]
    norm_num
  · change (rowsOfJoint fifthBackwardJoint false true).toReal = _
    rw [rowsOfJoint, dif_pos h₀, conditionalRow_mass, ENNReal.toReal_div, hc.2.1, fifth_input_false]
    norm_num

/-- Math Workspace anchor: #h-8d3d0fcd1f4abe79

For a biased binary source and a positive distortion below its smaller
mass, the independent forward flip spends strictly more information.
-/
theorem forward_flip_suboptimal (p t : ℝ≥0) (hp : (p : ℝ) < 1 / 2) (ht : 0 < t) (htp : t < p) :
    let hp' : p ≤ 1 := NNReal.coe_le_one.mp (hp.le.trans (by norm_num))
    let ht' : t ≤ 1 := htp.le.trans hp'
    let X := PMF.bernoulli p hp'
    let E := PMF.bernoulli t ht'
    let J := forwardBinaryJoint X E
    let q := (p : ℝ) + (1 - 2 * (p : ℝ)) * (t : ℝ)
    jointDistortion hamming J = t ∧
      (J.map Prod.snd true).toReal = q ∧
      mutualInformation J = binaryEntropyBits q - binaryEntropyBits t ∧
      (binaryRateDistortion p hp' t).toReal < mutualInformation J := by
  let hp' : p ≤ 1 := NNReal.coe_le_one.mp (hp.le.trans (by norm_num))
  let ht' : t ≤ 1 := htp.le.trans hp'
  let X := PMF.bernoulli p hp'
  let E := PMF.bernoulli t ht'
  let J := forwardBinaryJoint X E
  let q := (p : ℝ) + (1 - 2 * (p : ℝ)) * (t : ℝ)
  have hd : jointDistortion hamming J = t := by
    change jointDistortion hamming (forwardBinaryJoint X E) = _
    rw [forwardBinaryJoint_distortion]
    exact bernoulli_true_mass t ht'
  have hq : (J.map Prod.snd true).toReal = q := by
    change ((forwardBinaryJoint X E).map Prod.snd true).toReal = _
    rw [forwardBinaryJoint_output]
    change (PMF.bernoulli p hp' true).toReal + (1 - 2 * (PMF.bernoulli p hp' true).toReal) *
      (PMF.bernoulli t ht' true).toReal = _
    rw [bernoulli_true_mass, bernoulli_true_mass]
  have hi : mutualInformation J = binaryEntropyBits q - binaryEntropyBits t := by
    change mutualInformation (forwardBinaryJoint X E) = _
    rw [forwardBinaryJoint_information]
    change entropy (J.map Prod.snd) - entropy (PMF.bernoulli t ht') = _
    rw [entropy_bool_true_mass (J.map Prod.snd), hq, entropy_bernoulli ht']
    rfl
  refine ⟨hd, hq, hi, ?_⟩
  have htReal : (0 : ℝ) < t := by exact_mod_cast ht
  have htP : (t : ℝ) < p := by exact_mod_cast htp
  have hqt : (p : ℝ) < q := by
    dsimp [q]
    exact lt_add_of_pos_right _ (mul_pos (by linarith) htReal)
  have hqhalf : q < 1 / 2 := by
    have hmul : 0 < (1 - 2 * (p : ℝ)) * (1 / 2 - (t : ℝ)) := mul_pos (by linarith) (by linarith)
    dsimp [q]
    nlinarith only [hmul]
  have hlim : (t : ℝ) ≤ binaryThreshold p := le_min htP.le (by linarith)
  have hr := (binary_hamming_rate_distortion p hp' htReal.le).2.2
  rw [if_pos hlim] at hr
  have hmono := binaryEntropyBits_strictMonoOn
    ⟨NNReal.coe_nonneg p, hp.le⟩ ⟨(NNReal.coe_nonneg p).trans hqt.le, hqhalf.le⟩ hqt
  change (binaryRateDistortion p hp' t).toReal < mutualInformation J
  rw [hr, hi]
  exact sub_lt_sub_right hmono _

private theorem fifth_cost_calculation :
    binaryEntropyBits (1 / 5) - binaryEntropyBits (1 / 10) =
      (9 / 5 : ℝ) * Real.logb 2 3 - 13 / 5 := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  simp only [binaryEntropyBits, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    show 1 - (1 / 5 : ℝ) = 4 / 5 by norm_num, show 1 - (1 / 10 : ℝ) = 9 / 10 by norm_num, Real.logb]
  rw [Real.log_div (show (1 : ℝ) ≠ 0 by norm_num) (show (5 : ℝ) ≠ 0 by norm_num),
    Real.log_div (show (4 : ℝ) ≠ 0 by norm_num) (show (5 : ℝ) ≠ 0 by norm_num),
    Real.log_div (show (1 : ℝ) ≠ 0 by norm_num) (show (10 : ℝ) ≠ 0 by norm_num),
    Real.log_div (show (9 : ℝ) ≠ 0 by norm_num) (show (10 : ℝ) ≠ 0 by norm_num),
    Real.log_one, h4, h9, h10]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  ring

set_option exponentiation.threshold 400 in
private theorem fifth_cost_rounds :
    (2525 / 10000 : ℝ) < binaryEntropyBits (1 / 5) - binaryEntropyBits (1 / 10) ∧
      binaryEntropyBits (1 / 5) - binaryEntropyBits (1 / 10) < (2535 / 10000 : ℝ) := by
  have hA : (2 : ℝ) ^ 84 < (3 : ℝ) ^ 53 := by
    exact_mod_cast (show (2 : ℕ) ^ 84 < (3 : ℕ) ^ 53 by decide)
  have hB : (3 : ℝ) ^ 200 < (2 : ℝ) ^ 317 := by
    exact_mod_cast (show (3 : ℕ) ^ 200 < (2 : ℕ) ^ 317 by decide)
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hlogA := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hA
  have hlogB := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hB
  simp only [Real.logb_pow, hlog2, mul_one] at hlogA hlogB
  norm_num at hlogA hlogB
  rw [fifth_cost_calculation]
  constructor <;> linarith

theorem fifth_error_not_input_independent :
    ((fifthBackwardJoint.map fun z => (z.1, z.1 ^^ z.2)) (true, true)).toReal ≠
      (fifthBackwardJoint.map Prod.fst true).toReal * (binaryErrorLaw fifthBackwardJoint true).toReal := by
  have hm : ((fifthBackwardJoint.map fun z => (z.1, z.1 ^^ z.2)) (true, true)).toReal = 7 / 80 := by
    rw [PMF.map_apply, tsum_eq_single ((true, false) : Bool × Bool)]
    · rw [if_pos (by decide : (true, true) = (true, true ^^ false))]
      exact fifth_joint_cells.2.2.1
    · intro z hz
      have hn : (true, true) ≠ (z.1, z.1 ^^ z.2) := by
        rcases z with ⟨x, y⟩
        cases x <;> cases y <;> simp_all
      rw [if_neg hn]
  rw [hm, fifth_input_true, ← hamming_distortion_error, fifth_distortion]
  norm_num

/-- Math Workspace anchor: #h-541743427cf4d455

For p=1/5 and distortion 1/10, the backward and forward models give
different reproduction marginals and different information costs.
-/
theorem fifth_backward_forward_comparison :
    (fifthBackwardJoint.map Prod.snd true).toReal = 1 / 8 ∧
    jointDistortion hamming fifthBackwardJoint = 1 / 10 ∧
    rateDistortion fifthSource hamming (1 / 10) = ENNReal.ofReal (mutualInformation fifthBackwardJoint) ∧
    mutualInformation fifthBackwardJoint = binaryEntropyBits (1 / 5) - binaryEntropyBits (1 / 10) ∧
    (2525 / 10000 : ℝ) < mutualInformation fifthBackwardJoint ∧
    mutualInformation fifthBackwardJoint < (2535 / 10000 : ℝ) ∧
    ((forwardBinaryJoint fifthSource tenthError).map Prod.snd true).toReal = 13 / 50 ∧
    jointDistortion hamming (forwardBinaryJoint fifthSource tenthError) = 1 / 10 ∧
    mutualInformation (forwardBinaryJoint fifthSource tenthError) = binaryEntropyBits (13 / 50) - binaryEntropyBits (1 / 10) ∧
    mutualInformation fifthBackwardJoint < mutualInformation (forwardBinaryJoint fifthSource tenthError) := by
  have ht : (0 : ℝ≥0) < 1 / 10 := by
    apply NNReal.coe_lt_coe.mp
    norm_num
  have htp : (1 / 10 : ℝ≥0) < 1 / 5 := by
    apply NNReal.coe_lt_coe.mp
    norm_num
  have h := forward_flip_suboptimal (1 / 5) (1 / 10) (by norm_num) ht htp
  change jointDistortion hamming (forwardBinaryJoint fifthSource tenthError) = ((1 / 10 : ℝ≥0) : ℝ) ∧
    ((forwardBinaryJoint fifthSource tenthError).map Prod.snd true).toReal =
      ((1 / 5 : ℝ≥0) : ℝ) + (1 - 2 * ((1 / 5 : ℝ≥0) : ℝ)) * ((1 / 10 : ℝ≥0) : ℝ) ∧
    mutualInformation (forwardBinaryJoint fifthSource tenthError) =
      binaryEntropyBits (((1 / 5 : ℝ≥0) : ℝ) + (1 - 2 * ((1 / 5 : ℝ≥0) : ℝ)) * ((1 / 10 : ℝ≥0) : ℝ)) -
        binaryEntropyBits ((1 / 10 : ℝ≥0) : ℝ) ∧
    (rateDistortion fifthSource hamming (((1 / 10 : ℝ≥0) : ℝ))).toReal <
      mutualInformation (forwardBinaryJoint fifthSource tenthError) at h
  have hpC : (((1 / 5 : ℝ≥0) : ℝ)) = 1 / 5 := by norm_num
  have htC : (((1 / 10 : ℝ≥0) : ℝ)) = 1 / 10 := by norm_num
  have hq : (1 / 5 : ℝ) + (1 - 2 * (1 / 5)) * (1 / 10) = 13 / 50 := by norm_num
  rw [hpC, htC, hq, fifth_rate, ENNReal.toReal_ofReal (mutualInformation_nonneg _)] at h
  have hrounds := fifth_cost_rounds
  rw [← fifth_information] at hrounds
  exact ⟨fifth_output_true, fifth_distortion, fifth_rate, fifth_information,
    hrounds.1, hrounds.2, h.2.1, h.1, h.2.2.1, h.2.2.2⟩

end

end MathLibrary.InformationTheory.RateDistortion
