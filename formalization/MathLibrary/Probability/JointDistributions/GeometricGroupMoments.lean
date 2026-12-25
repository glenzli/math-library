import MathLibrary.Probability.DiscreteDistributions.GeometricWaiting
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace MathLibrary.Probability.JointDistributions

noncomputable section

private theorem threeQuarters_pos : (0 : ℝ) < 3/4 := by norm_num
private theorem threeQuarters_le_one : (3/4 : ℝ) ≤ 1 := by norm_num

/-- The observation reads one more than the geometric failure count. -/
def exponentialGroupLaw : Measure ℕ := geometricMeasure threeQuarters_pos threeQuarters_le_one

instance : IsProbabilityMeasure exponentialGroupLaw :=
  isProbabilityMeasure_geometricMeasure threeQuarters_pos threeQuarters_le_one

def exponentialGroupIndex (k : ℕ) : ℕ := k + 1

def exponentialReadout (base : ℝ) (k : ℕ) : ℝ := base ^ exponentialGroupIndex k

private def groupWeight (k : ℕ) : ℝ := 3 * (1/4 : ℝ) ^ (k + 1)

private theorem groupWeight_pos (k : ℕ) : 0 < groupWeight k := by
  unfold groupWeight
  positivity

private theorem groupLaw_atom (k : ℕ) : exponentialGroupLaw {k} = ENNReal.ofReal (groupWeight k) := by
  rw [exponentialGroupLaw, geometricMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change ENNReal.ofReal (geometricPMFReal (3/4) k) = _
  congr 1
  rw [geometricPMFReal, groupWeight, show (1 : ℝ) - 3/4 = 1/4 by norm_num, pow_succ]
  ring

private theorem groupIndex_fiber {n : ℕ} (hn : 0 < n) :
    {k | exponentialGroupIndex k = n} = {n - 1} := by
  ext k
  simp only [exponentialGroupIndex, mem_setOf_eq, mem_singleton_iff]
  omega

/-- The observed positive index has exactly the textbook masses. -/
theorem exponentialGroup_observation_mass {n : ℕ} (hn : 0 < n) :
    exponentialGroupLaw.real {k | exponentialGroupIndex k = n} = 3 * (1/4 : ℝ) ^ n := by
  rw [groupIndex_fiber hn, measureReal_def, groupLaw_atom, ENNReal.toReal_ofReal (groupWeight_pos _).le,
    groupWeight, Nat.sub_add_cancel hn]

/-- Conditioning on the observed index selects the unique corresponding outcome. -/
theorem exponentialGroup_conditional_law {n : ℕ} (hn : 0 < n) :
    exponentialGroupLaw[|{k | exponentialGroupIndex k = n}] = Measure.dirac (n - 1) := by
  rw [groupIndex_fiber hn, ProbabilityTheory.cond, Measure.restrict_singleton, smul_smul,
    ENNReal.inv_mul_cancel ?_ (measure_ne_top _ _), one_smul]
  rw [groupLaw_atom, ne_eq, ENNReal.ofReal_eq_zero]
  exact not_le_of_gt (groupWeight_pos _)

/-- At every observed index the score is deterministic with a finite real mean. -/
theorem exponentialGroup_conditional_moments (base : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ k, exponentialReadout base k ∂(exponentialGroupLaw[|{k | exponentialGroupIndex k = n}])) = base ^ n ∧
      Var[exponentialReadout base; exponentialGroupLaw[|{k | exponentialGroupIndex k = n}]] = 0 := by
  rw [exponentialGroup_conditional_law hn, variance_eq_integral Measurable.of_discrete.aemeasurable]
  simp [integral_dirac, exponentialReadout, exponentialGroupIndex, Nat.sub_add_cancel hn]

private theorem groupLaw_lintegral (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∫⁻ k, ENNReal.ofReal (f k) ∂exponentialGroupLaw) =
      ∑' k, ENNReal.ofReal (f k * groupWeight k) := by
  rw [lintegral_countable']
  exact tsum_congr fun k => by rw [groupLaw_atom, ENNReal.ofReal_mul (hf k)]

private theorem readout_mul_groupWeight (base : ℝ) (k : ℕ) :
    exponentialReadout base k * groupWeight k = 3 * (base / 4) ^ (k + 1) := by
  rw [exponentialReadout, exponentialGroupIndex, groupWeight, div_eq_mul_inv,
    show (4 : ℝ)⁻¹ = 1/4 from (one_div _).symm, mul_pow]
  ring

private theorem binaryReadout_nonnegative (k : ℕ) : 0 ≤ exponentialReadout 2 k := by
  unfold exponentialReadout
  positivity

private theorem binaryReadout_lintegral :
    (∫⁻ k, ENNReal.ofReal (exponentialReadout 2 k) ∂exponentialGroupLaw) = 3 := by
  rw [groupLaw_lintegral _ binaryReadout_nonnegative]
  simp_rw [readout_mul_groupWeight, show (2/4 : ℝ) = 1/2 by norm_num, pow_succ', ← mul_assoc]
  have hS := ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ) < 1)).mul_left ((3 : ℝ) * (1/2)))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hS, tsum_mul_left, tsum_geometric_two]
  norm_num

/-- The base-two readout is integrable, with mean three. -/
theorem binaryReadout_mean : Integrable (exponentialReadout 2) exponentialGroupLaw ∧
    (∫ k, exponentialReadout 2 k ∂exponentialGroupLaw) = 3 := by
  have hNN := ae_of_all exponentialGroupLaw binaryReadout_nonnegative
  have hm : AEStronglyMeasurable (exponentialReadout 2) exponentialGroupLaw := .of_discrete
  constructor
  · exact ⟨hm, (hasFiniteIntegral_iff_ofReal hNN).mpr (binaryReadout_lintegral ▸ ENNReal.ofNat_lt_top)⟩
  · rw [integral_eq_lintegral_of_nonneg_ae hNN hm, binaryReadout_lintegral]
    norm_num

private theorem binaryReadout_sq (k : ℕ) : exponentialReadout 2 k ^ 2 = exponentialReadout 4 k := by
  unfold exponentialReadout
  rw [← pow_mul, Nat.mul_comm (exponentialGroupIndex k) 2, pow_mul]
  norm_num

private theorem binarySquaredResidual_term_ge (k : ℕ) :
    3/4 ≤ (exponentialReadout 2 (k + 2) - 3) ^ 2 * groupWeight (k + 2) := by
  let x := exponentialReadout 2 (k + 2)
  have h8 : 8 ≤ x := by
    change (8 : ℝ) ≤ 2 ^ (k + 2 + 1)
    rw [show k + 2 + 1 = k + 3 by omega, pow_add]
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    norm_num at *
    linarith
  have hSq : x ^ 2 / 4 ≤ (x - 3) ^ 2 := by
    have hle : x / 2 ≤ x - 3 := by linarith
    nlinarith [sq_le_sq₀ (show 0 ≤ x / 2 by positivity) (show 0 ≤ x - 3 by linarith) |>.mpr hle]
  have hIdentity : x ^ 2 * groupWeight (k + 2) = 3 := by
    change exponentialReadout 2 (k + 2) ^ 2 * groupWeight (k + 2) = 3
    rw [binaryReadout_sq, readout_mul_groupWeight]
    norm_num
  calc
    3/4 = (x ^ 2 / 4) * groupWeight (k + 2) := by
      rw [div_mul_eq_mul_div, hIdentity]
    _ ≤ _ := mul_le_mul_of_nonneg_right hSq (groupWeight_pos _).le

/-- The base-two readout has infinite extended variance, despite zero within-group variances. -/
theorem binaryReadout_extendedVariance : eVar[exponentialReadout 2; exponentialGroupLaw] = ∞ := by
  rw [evariance_eq_lintegral_ofReal, binaryReadout_mean.2, groupLaw_lintegral _ (fun _ => sq_nonneg _)]
  let term (k : ℕ) := ENNReal.ofReal ((exponentialReadout 2 k - 3) ^ 2 * groupWeight k)
  change (∑' k, term k) = ∞
  have h0 : ENNReal.ofReal (3/4 : ℝ) ≠ 0 := by norm_num [ENNReal.ofReal_eq_zero]
  refine top_le_iff.mp ?_
  calc
    ∞ = ∑' _k : ℕ, ENNReal.ofReal (3/4 : ℝ) := (ENNReal.tsum_const_eq_top_of_ne_zero h0).symm
    _ ≤ ∑' k, term (k + 2) := ENNReal.tsum_le_tsum (fun k =>
      ENNReal.ofReal_le_ofReal (binarySquaredResidual_term_ge k))
    _ ≤ ∑' k, term k := ENNReal.tsum_comp_le_tsum_of_injective (f := fun k : ℕ => k + 2)
      (fun _ _ h => Nat.add_right_cancel h) term

/-- Changing the score to the base-four exponential gives infinite nonnegative mean. -/
theorem quaternaryReadout_extended_mean :
    (∫⁻ k, ENNReal.ofReal (exponentialReadout 4 k) ∂exponentialGroupLaw) = ∞ := by
  rw [groupLaw_lintegral _ (fun k => by unfold exponentialReadout; positivity)]
  simp_rw [readout_mul_groupWeight, show (4/4 : ℝ) = 1 by norm_num, one_pow, mul_one, ENNReal.ofReal_ofNat]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)

end

end MathLibrary.Probability.JointDistributions
