import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Ring

namespace MathLibrary.ClassicalNumberTheory
open Complex
open scoped BigOperators ComplexConjugate

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- The exact original correlation sum, with the true complex
conjugate of the multiplicative character at the shifted field input.
Math Workspace anchor: h-4182ca3bf9ea9bb4 -/
noncomputable def jacobiCharacterCorrelation (χ : MulChar (ZMod p) ℂ) (a : ZMod p) : ℂ :=
  ∑ x : ZMod p, χ x * conj (χ (x-a))

omit [Fact (Nat.Prime p)] in
/-- The actual complex conjugate character is the native inverse,
pointwise on the entire finite field including zero, by the native
finite-unit-group theorem.
Math Workspace anchor: h-4182ca3bf9ea9bb4 -/
theorem jacobiCorrelation_conj (χ : MulChar (ZMod p) ℂ) (x : ZMod p) :
    conj (χ x)=χ⁻¹ x := by
  simpa only [Complex.star_def] using MulChar.star_apply' χ x

omit [Fact (Nat.Prime p)] in
/-- The product with its true conjugate is precisely the actual
zero-extended trivial multiplicative character.
Math Workspace anchor: h-4182ca3bf9ea9bb4 -/
theorem jacobiCorrelation_diag_term (χ : MulChar (ZMod p) ℂ) (x : ZMod p) :
    χ x*conj (χ x)=(1:MulChar (ZMod p) ℂ) x := by
  rw [jacobiCorrelation_conj p χ x,←MulChar.mul_apply,mul_inv_cancel]

/-- Each zero-shift contribution is actually zero at zero and one on
every nonzero field element; no fictitious value at the zero input.
Math Workspace anchor: h-4182ca3bf9ea9bb4 -/
theorem jacobiCorrelation_diagonal_values (χ : MulChar (ZMod p) ℂ) :
    χ 0*conj (χ 0)=0 ∧ ∀ x : ZMod p, x≠0 → χ x*conj (χ x)=1 := by
  constructor
  · rw [jacobiCorrelation_diag_term p χ 0,MulChar.map_zero]
  · intro x hx
    rw [jacobiCorrelation_diag_term p χ x,MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

/-- The actual original finite sum reindexed by the genuine permutation
u↦au of the entire field; this is valid exactly when a is nonzero.
Math Workspace anchor: h-4182ca3bf9ea9bb4 -/
theorem jacobiCorrelation_scale (χ : MulChar (ZMod p) ℂ) (a : ZMod p) (ha : a≠0) :
    jacobiCharacterCorrelation p χ a =
      ∑ u : ZMod p, χ (a*u)*conj (χ (a*u-a)) := by
  unfold jacobiCharacterCorrelation
  exact (Equiv.sum_comp (Equiv.mulLeft₀ a ha)
    (fun x : ZMod p => χ x*conj (χ (x-a)))).symm

/-- Exact scaled summand: χ(a)conj χ(a)=1, and the true algebraic
shift a(u−1)=a(−1)(1−u) accounts for the source conjugate sign factor.
Math Workspace anchor: h-4182ca3bf9ea9bb4 -/
theorem jacobiCorrelation_scaled_term (χ : MulChar (ZMod p) ℂ)
    (a u : ZMod p) (ha : a≠0) :
    χ (a*u)*conj (χ (a*u-a))=conj (χ (-1))*χ u*conj (χ (1-u)) := by
  have he : a*u-a=a*(-1)*(1-u) := by ring
  calc
    _ = χ a*χ u*(conj (χ a)*conj (χ (-1))*conj (χ (1-u))) := by
      rw [he]
      simp only [map_mul]
    _ = (χ a*conj (χ a))*(conj (χ (-1))*χ u*conj (χ (1-u))) := by ring
    _ = _ := by rw [(jacobiCorrelation_diagonal_values p χ).2 a ha,one_mul]

/-- Exact relation to the genuine native inverse-character Jacobi sum
after the nonzero shift, as in the paired answer.
Math Workspace anchor: h-4182ca3bf9ea9bb4 -/
theorem jacobiCorrelation_jacobi (χ : MulChar (ZMod p) ℂ) (a : ZMod p) (ha : a≠0) :
    jacobiCharacterCorrelation p χ a=conj (χ (-1))*jacobiSum χ χ⁻¹ := by
  rw [jacobiCorrelation_scale p χ a ha]
  calc
    _ = ∑ u : ZMod p, conj (χ (-1))*(χ u*χ⁻¹ (1-u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [jacobiCorrelation_scaled_term p χ a u ha,jacobiCorrelation_conj p χ (1-u)]
      ring
    _ = _ := by rw [jacobiSum,Finset.mul_sum]

/-- Exact true nonzero-shift value −1 for every native nontrivial
character, using the genuine inverse-character exception.
Math Workspace anchor: h-4182ca3bf9ea9bb4 -/
theorem jacobiCorrelation_nonzero (χ : MulChar (ZMod p) ℂ) (hχ : χ≠1)
    (a : ZMod p) (ha : a≠0) : jacobiCharacterCorrelation p χ a= -1 := by
  rw [jacobiCorrelation_jacobi p χ a ha,jacobiSum_nontrivial_inv hχ,mul_neg,
    mul_comm (conj (χ (-1))) (χ (-1)),
    (jacobiCorrelation_diagonal_values p χ).2 (-1) (neg_ne_zero.mpr one_ne_zero)]

/-- At zero shift the actual full sum is the unit-group cardinality
p−1; the source's true all-field sum includes the zero contribution.
Math Workspace anchor: h-4182ca3bf9ea9bb4 -/
theorem jacobiCorrelation_zero (χ : MulChar (ZMod p) ℂ) :
    jacobiCharacterCorrelation p χ 0=((p-1:ℕ):ℂ) := by
  unfold jacobiCharacterCorrelation
  simp_rw [sub_zero,jacobiCorrelation_diag_term p χ]
  rw [MulChar.sum_one_eq_card_units,ZMod.card_units]

/-- Complete original correlation for every shift, with exact
nontriviality premise and both zero and nonzero conclusions.
Math Workspace anchor: h-4182ca3bf9ea9bb4 -/
theorem jacobiCorrelation_all (χ : MulChar (ZMod p) ℂ) (hχ : χ≠1) (a : ZMod p) :
    jacobiCharacterCorrelation p χ a=(if a=0 then ((p-1:ℕ):ℂ) else -1) := by
  by_cases h : a=0
  · rw [h,if_pos rfl,jacobiCorrelation_zero p χ]
  · rw [if_neg h,jacobiCorrelation_nonzero p χ hχ a h]

#check jacobiCharacterCorrelation
#print axioms jacobiCharacterCorrelation
#check jacobiCorrelation_conj
#print axioms jacobiCorrelation_conj
#check jacobiCorrelation_diag_term
#print axioms jacobiCorrelation_diag_term
#check jacobiCorrelation_diagonal_values
#print axioms jacobiCorrelation_diagonal_values
#check jacobiCorrelation_scale
#print axioms jacobiCorrelation_scale
#check jacobiCorrelation_scaled_term
#print axioms jacobiCorrelation_scaled_term
#check jacobiCorrelation_jacobi
#print axioms jacobiCorrelation_jacobi
#check jacobiCorrelation_nonzero
#print axioms jacobiCorrelation_nonzero
#check jacobiCorrelation_zero
#print axioms jacobiCorrelation_zero
#check jacobiCorrelation_all
#print axioms jacobiCorrelation_all

end MathLibrary.ClassicalNumberTheory
