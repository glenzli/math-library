import MathLibrary.InformationTheory.RateDistortion.Finite.Model
import MathLibrary.InformationTheory.FiniteEntropyTables

/-!
# The error bit and the backward model
-/

open Set
open scoped BigOperators ENNReal NNReal

namespace MathLibrary.InformationTheory.RateDistortion

noncomputable section

/-- Mathlib's binary entropy in natural units, expressed in bits. -/
def binaryEntropyBits (r : ℝ) : ℝ := Real.binEntropy r / Real.log 2

theorem binaryEntropyBits_strictMonoOn : StrictMonoOn binaryEntropyBits (Icc 0 (1 / 2)) := by
  intro x hx y hy h
  have h2 : (1 / 2 : ℝ) = 2⁻¹ := one_div _
  rw [h2] at hx hy
  exact div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn hx hy h) (Real.log_pos (by norm_num))

theorem bool_false_mass (p : PMF Bool) : (p false).toReal = 1 - (p true).toReal := by
  have h := sum_mass_toReal p
  rw [Fintype.sum_bool] at h
  linarith

theorem bool_pmf_ext_true {p q : PMF Bool} (h : (p true).toReal = (q true).toReal) : p = q := by
  apply PMF.ext
  intro i
  apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top i) (q.apply_ne_top i)).mp
  cases i
  · rw [bool_false_mass p, bool_false_mass q, h]
  · exact h

theorem bernoulli_true_mass (q : ℝ≥0) (hq : q ≤ 1) :
    (PMF.bernoulli q hq true).toReal = q := by
  simp only [PMF.bernoulli_apply, Bool.cond_true, ENNReal.coe_toReal]

theorem entropy_bool_true_mass (p : PMF Bool) : entropy p = binaryEntropyBits (p true).toReal := by
  rw [entropy, Fintype.sum_bool, bool_false_mass, binaryEntropyBits,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Hamming distortion is one exactly on a disagreement. -/
def hamming (x y : Bool) : ℝ := if x = y then 0 else 1

/-- The error indicator in a joint source and reproduction law. -/
def binaryErrorLaw (J : PMF (Bool × Bool)) : PMF Bool := J.map fun z => z.1 ^^ z.2

theorem hamming_distortion_error (J : PMF (Bool × Bool)) :
    jointDistortion hamming J = (binaryErrorLaw J true).toReal := by
  unfold binaryErrorLaw jointDistortion
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    cases x <;> cases y <;> simp [hamming]
  · intro z _
    split
    · exact J.apply_ne_top z
    · exact ENNReal.zero_ne_top

/-- Given the reproduction, the error bit and the original input determine each other. -/
def reproductionErrorEquiv : (Bool × Bool) ≃ (Bool × Bool) where
  toFun z := (z.2, z.1 ^^ z.2)
  invFun z := (z.1 ^^ z.2, z.1)
  left_inv := by rintro ⟨x, y⟩; cases x <;> cases y <;> decide
  right_inv := by rintro ⟨x, y⟩; cases x <;> cases y <;> decide

theorem binary_information_error_identity (J : PMF (Bool × Bool)) :
    mutualInformation J = entropy (J.map Prod.fst) - entropy (binaryErrorLaw J) +
      mutualInformation (J.map reproductionErrorEquiv) := by
  have hY : (J.map reproductionErrorEquiv).map Prod.fst = J.map Prod.snd := by
    rw [PMF.map_comp]
    rfl
  have hE : (J.map reproductionErrorEquiv).map Prod.snd = binaryErrorLaw J := by
    rw [PMF.map_comp]
    rfl
  rw [mutualInformation_entropy_identity J, mutualInformation_entropy_identity (J.map _),
    hY, hE, entropy_map_equiv reproductionErrorEquiv J]
  ring

theorem binary_information_ge_entropy_sub_error (J : PMF (Bool × Bool)) :
    entropy (J.map Prod.fst) - binaryEntropyBits (jointDistortion hamming J) ≤ mutualInformation J := by
  rw [hamming_distortion_error, ← entropy_bool_true_mass, binary_information_error_identity]
  exact le_add_of_nonneg_right (mutualInformation_nonneg _)

/-- First draw the reproduction and error independently, then recover the input. -/
def backwardBinaryJoint (Y E : PMF Bool) : PMF (Bool × Bool) :=
  (productLaw Y E).map reproductionErrorEquiv.symm

theorem backwardBinaryJoint_mass (Y E : PMF Bool) (x y : Bool) :
    backwardBinaryJoint Y E (x, y) = Y y * E (x ^^ y) := by
  rw [backwardBinaryJoint, PMF.map_apply, tsum_eq_single (reproductionErrorEquiv (x, y))]
  · rw [if_pos (Equiv.symm_apply_apply reproductionErrorEquiv (x, y)).symm]
    rfl
  · intro z hz
    have hn : (x, y) ≠ reproductionErrorEquiv.symm z := fun h =>
      hz (by simpa using (congrArg reproductionErrorEquiv h).symm)
    rw [if_neg hn]

theorem backwardBinaryJoint_relabel (Y E : PMF Bool) :
    (backwardBinaryJoint Y E).map reproductionErrorEquiv = productLaw Y E := by
  rw [backwardBinaryJoint, PMF.map_comp]
  have h : (reproductionErrorEquiv : (Bool × Bool) → (Bool × Bool)) ∘ reproductionErrorEquiv.symm = id := by
    funext z
    exact reproductionErrorEquiv.apply_symm_apply z
  rw [h, PMF.map_id]

theorem backwardBinaryJoint_reproduction (Y E : PMF Bool) : (backwardBinaryJoint Y E).map Prod.snd = Y := by
  have h := congrArg (fun J : PMF (Bool × Bool) => J.map Prod.fst) (backwardBinaryJoint_relabel Y E)
  change ((backwardBinaryJoint Y E).map reproductionErrorEquiv).map Prod.fst =
    (productLaw Y E).map Prod.fst at h
  rw [PMF.map_comp, productLaw_fst] at h
  exact h

theorem backwardBinaryJoint_error (Y E : PMF Bool) : binaryErrorLaw (backwardBinaryJoint Y E) = E := by
  have h := congrArg (fun J : PMF (Bool × Bool) => J.map Prod.snd) (backwardBinaryJoint_relabel Y E)
  change ((backwardBinaryJoint Y E).map reproductionErrorEquiv).map Prod.snd =
    (productLaw Y E).map Prod.snd at h
  rw [PMF.map_comp, productLaw_snd] at h
  exact h

theorem backwardBinaryJoint_input_mass (Y E : PMF Bool) :
    ((backwardBinaryJoint Y E).map Prod.fst true).toReal =
      (E true).toReal + (Y true).toReal * (1 - 2 * (E true).toReal) := by
  rw [fst_mass, ENNReal.toReal_sum (fun y _ => (backwardBinaryJoint Y E).apply_ne_top (true, y)),
    Fintype.sum_bool]
  simp only [backwardBinaryJoint_mass, Bool.true_xor, Bool.not_true, Bool.not_false, ENNReal.toReal_mul]
  rw [bool_false_mass Y, bool_false_mass E]
  ring

theorem backwardBinaryJoint_distortion (Y E : PMF Bool) :
    jointDistortion hamming (backwardBinaryJoint Y E) = (E true).toReal := by
  rw [hamming_distortion_error, backwardBinaryJoint_error]

theorem backwardBinaryJoint_information (Y E : PMF Bool) :
    mutualInformation (backwardBinaryJoint Y E) =
      entropy ((backwardBinaryJoint Y E).map Prod.fst) - entropy E := by
  rw [binary_information_error_identity, backwardBinaryJoint_error, backwardBinaryJoint_relabel]
  have hz : mutualInformation (productLaw Y E) = 0 := by
    apply (mutualInformation_eq_zero_iff _).mpr
    intro x y
    rw [productLaw_mass, productLaw_fst, productLaw_snd]
  rw [hz, add_zero]

/-- The same independent flip, applied in the forward direction from the input. -/
def forwardBinaryJoint (X E : PMF Bool) : PMF (Bool × Bool) :=
  (backwardBinaryJoint X E).map Prod.swap

theorem forwardBinaryJoint_input (X E : PMF Bool) : (forwardBinaryJoint X E).map Prod.fst = X := by
  rw [forwardBinaryJoint, PMF.map_comp]
  exact backwardBinaryJoint_reproduction X E

theorem forwardBinaryJoint_output (X E : PMF Bool) :
    ((forwardBinaryJoint X E).map Prod.snd true).toReal =
      (X true).toReal + (1 - 2 * (X true).toReal) * (E true).toReal := by
  rw [forwardBinaryJoint, PMF.map_comp]
  change ((backwardBinaryJoint X E).map Prod.fst true).toReal = _
  rw [backwardBinaryJoint_input_mass]
  ring

theorem forwardBinaryJoint_distortion (X E : PMF Bool) :
    jointDistortion hamming (forwardBinaryJoint X E) = (E true).toReal := by
  have h (J : PMF (Bool × Bool)) : binaryErrorLaw (J.map Prod.swap) = binaryErrorLaw J := by
    rw [binaryErrorLaw, PMF.map_comp, binaryErrorLaw]
    congr 1
    funext z
    exact Bool.xor_comm z.2 z.1
  rw [hamming_distortion_error, forwardBinaryJoint, h, backwardBinaryJoint_error]

theorem forwardBinaryJoint_information (X E : PMF Bool) :
    mutualInformation (forwardBinaryJoint X E) =
      entropy ((forwardBinaryJoint X E).map Prod.snd) - entropy E := by
  rw [forwardBinaryJoint, mutualInformation_swap, backwardBinaryJoint_information, PMF.map_comp]
  rfl

end

end MathLibrary.InformationTheory.RateDistortion
