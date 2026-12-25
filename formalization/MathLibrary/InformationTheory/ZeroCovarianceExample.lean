import MathLibrary.InformationTheory.DeterministicEntropy
import MathLibrary.InformationTheory.MaximumEntropy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.Moments.Covariance

/-! A three-point law with zero covariance and positive mutual information. -/

namespace MathLibrary.InformationTheory

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

local instance : MeasurableSpace (Fin 3) := ⊤
local instance : MeasurableSingletonClass (Fin 3) := ⟨fun _ => trivial⟩

/-- The ordered labels for the real outcomes −1, 0, and 1. -/
def signedValue : Fin 3 → ℝ := ![-1, 0, 1]

/-- The Boolean label for the square of a signed value. -/
def squareLabel (i : Fin 3) : Bool := decide (i ≠ 1)

theorem sign_square_labels :
    Function.Injective signedValue ∧ Function.Injective (fun b : Bool => (cond b 1 0 : ℝ)) ∧
      ∀ i, signedValue i ^ 2 = (cond (squareLabel i) 1 0 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [signedValue, Fin.reduceEq] at *
  · intro a b h
    cases a <;> cases b <;> norm_num at *
  · intro i
    fin_cases i <;> norm_num [signedValue, squareLabel, Fin.reduceEq]

/-- The uniform law on the three labels. -/
def uniformSigns : PMF (Fin 3) := PMF.uniformOfFintype (Fin 3)

theorem uniformSigns_mass (i : Fin 3) : (uniformSigns i).toReal = 1 / 3 := by
  rw [uniformSigns, PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  norm_num

/-- The covariance vanishes under the actual finite probability measure. Signed first and
product moments vanish even though the squared coordinate has positive mean. -/
theorem sign_square_covariance :
    (∫ i, signedValue i ∂uniformSigns.toMeasure) = 0 ∧
      (∫ i, signedValue i ^ 2 ∂uniformSigns.toMeasure) = 2 / 3 ∧
      (∫ i, signedValue i * signedValue i ^ 2 ∂uniformSigns.toMeasure) = 0 ∧
      ProbabilityTheory.covariance signedValue (fun i => signedValue i ^ 2) uniformSigns.toMeasure = 0 := by
  have hX : (∫ i, signedValue i ∂uniformSigns.toMeasure) = 0 := by
    rw [PMF.integral_eq_sum, Fin.sum_univ_three]
    simp only [uniformSigns_mass, smul_eq_mul]
    change (1 / 3 : ℝ) * (-1) + 1 / 3 * 0 + 1 / 3 * 1 = 0
    norm_num
  have hY : (∫ i, signedValue i ^ 2 ∂uniformSigns.toMeasure) = 2 / 3 := by
    rw [PMF.integral_eq_sum, Fin.sum_univ_three]
    simp only [uniformSigns_mass, smul_eq_mul]
    change (1 / 3 : ℝ) * (-1)^2 + 1 / 3 * 0^2 + 1 / 3 * 1^2 = _
    norm_num
  have hXY : (∫ i, signedValue i * signedValue i ^ 2 ∂uniformSigns.toMeasure) = 0 := by
    rw [PMF.integral_eq_sum, Fin.sum_univ_three]
    simp only [uniformSigns_mass, smul_eq_mul]
    change (1 / 3 : ℝ) * ((-1) * (-1)^2) + 1 / 3 * (0 * 0^2) + 1 / 3 * (1 * 1^2) = 0
    norm_num
  refine ⟨hX, hY, hXY, ?_⟩
  rw [ProbabilityTheory.covariance, hX, hY, PMF.integral_eq_sum, Fin.sum_univ_three]
  simp only [uniformSigns_mass, smul_eq_mul, sub_zero]
  change (1 / 3 : ℝ) * ((-1) * ((-1)^2 - 2 / 3)) + 1 / 3 * (0 * (0^2 - 2 / 3)) +
    1 / 3 * (1 * (1^2 - 2 / 3)) = 0
  norm_num

/-- A copy of the first label together with the Boolean label of its square. -/
def signSquareJoint : PMF (Fin 3 × Bool) := uniformSigns.map fun i => (i, squareLabel i)

theorem signSquare_marginal (b : Bool) :
    (signSquareJoint.map Prod.snd b).toReal = cond b (2 / 3 : ℝ) (1 / 3 : ℝ) := by
  have hp : signSquareJoint.map Prod.snd = uniformSigns.map squareLabel := PMF.map_comp _ _ _
  have p0 : squareLabel 0 = true := by decide
  have p1 : squareLabel 1 = false := by decide
  have p2 : squareLabel 2 = true := by decide
  rw [hp, PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
  cases b
  · simp [p0, p1, p2, uniformSigns_mass]
  · norm_num [p0, p1, p2, uniformSigns_mass,
      ENNReal.toReal_add (uniformSigns.apply_ne_top 0) (uniformSigns.apply_ne_top 2)]

/-- The square is determined by the sign label but has a nondegenerate law. Its entropy is
exactly the mutual information and it is strictly positive. -/
theorem sign_square_positive_information :
    conditionalEntropy signSquareJoint = 0 ∧
      mutualInformation signSquareJoint = entropy (signSquareJoint.map Prod.snd) ∧
      mutualInformation signSquareJoint =
        -(1 / 3 : ℝ) * Real.logb 2 (1 / 3) - (2 / 3 : ℝ) * Real.logb 2 (2 / 3) ∧
      0 < mutualInformation signSquareJoint := by
  have hz : conditionalEntropy signSquareJoint = 0 := by
    apply (conditionalEntropy_eq_zero_iff_function _).mpr
    refine ⟨squareLabel, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr ?_⟩
    rw [signSquareJoint, PMF.support_map]
    rintro _ ⟨i, _, rfl⟩
    rfl
  have hi := (mutualInformation_conditional_entropy signSquareJoint).2
  rw [hz, sub_zero] at hi
  refine ⟨hz, hi, ?_, ?_⟩
  · rw [hi, entropy, Fintype.sum_bool, signSquare_marginal, signSquare_marginal]
    simp only [Bool.cond_true, Bool.cond_false, Real.negMulLog_def, ← Real.log_div_log]
    ring
  · rw [hi]
    refine lt_of_le_of_ne (entropy_nonneg _) fun he => ?_
    obtain ⟨b, hb⟩ := (entropy_eq_zero_iff _).mp he.symm
    have hm := congrArg ENNReal.toReal hb
    rw [signSquare_marginal, ENNReal.toReal_one] at hm
    cases b <;> norm_num at hm

end

end MathLibrary.InformationTheory
