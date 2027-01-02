import MathLibrary.ClassicalNumberTheory.QuarticFermatJacobiNumerator
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.GaussSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Exercise44.2: the actual native three-character weight for
coefficients (1,1,−t), and the odd-parity reciprocal root. Direct
Gauss and Jacobi identities over the base prime field only. -/

namespace MathLibrary.ClassicalNumberTheory
open Complex
open scoped BigOperators ComplexConjugate

/-- The actual three original nonzero coefficients.
Math Workspace anchor: h-f0f9620df80e3f4e -/
def diagonalCurveCoefficients (p : ℕ) (t : ZMod p) : Fin 3 → ZMod p :=
  ![1,1,-t]

/-- For the source's nonzero t in the native prime field, all three
coefficients are nonzero.
Math Workspace anchor: h-f0f9620df80e3f4e -/
theorem diagonalCurve_coefficients_nonzero (p : ℕ) [Fact (Nat.Prime p)]
    (t : ZMod p) (ht : t≠0) : ∀ i,diagonalCurveCoefficients p t i≠0 := by
  intro i
  fin_cases i
  · exact one_ne_zero
  · exact one_ne_zero
  · exact neg_ne_zero.mpr ht

/-- The actual native three-character tuple determined by the two
Fermat indices, with third character the inverse product.
Math Workspace anchor: h-f0f9620df80e3f4e -/
noncomputable def diagonalCurveCharacters (p : ℕ) [Fact (Nat.Prime p)]
    (χ η : MulChar (ZMod p) ℂ) : Fin 3 → MulChar (ZMod p) ℂ :=
  ![χ,η,(χ*η)⁻¹]

/-- The third character is uniquely the inverse product when the
total character product is trivial.
Math Workspace anchor: h-f0f9620df80e3f4e -/
theorem diagonalCurve_third_unique (p : ℕ) [Fact (Nat.Prime p)]
    (χ η ξ : MulChar (ZMod p) ℂ) :
    χ*η*ξ=1 ↔ ξ=(χ*η)⁻¹ := by
  rw [mul_comm (χ*η) ξ]
  exact eq_inv_iff_mul_eq_one.symm

/-- Genuine membership conditions for the source's degree-three
surviving tuple of nontrivial mth-order characters: the first pair
and its product are nontrivial, and both mth powers are one.
Math Workspace anchor: h-f0f9620df80e3f4e -/
theorem diagonalCurve_tuple_valid (p m : ℕ) [Fact (Nat.Prime p)]
    (χ η : MulChar (ZMod p) ℂ) (hχ : χ≠1) (hη : η≠1)
    (hθη : χ*η≠1) (hχm : χ^m=1) (hηm : η^m=1) :
    (∀ i,(diagonalCurveCharacters p χ η i)^m=1 ∧ diagonalCurveCharacters p χ η i≠1) ∧
      (∏ i,diagonalCurveCharacters p χ η i)=1 := by
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨hχm,hχ⟩
    · exact ⟨hηm,hη⟩
    · change ((χ*η)⁻¹)^m=1 ∧ (χ*η)⁻¹≠1
      constructor
      · rw [inv_pow,mul_pow,hχm,hηm,mul_one,inv_one]
      · intro h
        exact hθη (inv_eq_one.mp h)
  · rw [Fin.prod_univ_three]
    change χ*η*(χ*η)⁻¹=1
    exact mul_inv_cancel (χ*η)

/-- The native inverse character agrees pointwise with actual complex
conjugation, as in the original bar notation.
Math Workspace anchor: h-f0f9620df80e3f4e -/
theorem diagonalCurve_third_conjugate (p : ℕ) [Fact (Nat.Prime p)]
    (χ η : MulChar (ZMod p) ℂ) (x : ZMod p) :
    diagonalCurveCharacters p χ η 2 x=conj ((χ*η) x) := by
  change (χ*η)⁻¹ x=conj ((χ*η) x)
  exact (MulChar.star_apply' _ _).symm

/-- Every genuine multiplicative character has θ(−1)²=1.
Math Workspace anchor: h-f0f9620df80e3f4e -/
theorem diagonalCurve_neg_one_square (p : ℕ) [Fact (Nat.Prime p)]
    (θ : MulChar (ZMod p) ℂ) : (θ (-1))^2=1 := by
  calc
    _ = θ ((-1)^2) := (map_pow θ (-1) 2).symm
    _ = 1 := by rw [neg_one_sq,map_one]

/-- Same-additive-character inverse Gauss product, from the native
primitive additive character and the actual inverse-character
product theorem.
Math Workspace anchor: h-f0f9620df80e3f4e -/
theorem diagonalCurve_gauss_inverse_product (p : ℕ) [Fact (Nat.Prime p)]
    (θ : MulChar (ZMod p) ℂ) (hθ : θ≠1) :
    gaussSum θ ZMod.stdAddChar*gaussSum θ⁻¹ ZMod.stdAddChar=θ (-1)*(p:ℂ) := by
  have hflip := mul_gaussSum_inv_eq_gaussSum θ⁻¹ (ZMod.stdAddChar (N:=p))
  have hprod := gaussSum_mul_gaussSum_eq_card hθ (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at hprod
  have hneg : θ⁻¹ (-1)=θ (-1) := by
    simp only [MulChar.inv_apply',inv_neg,inv_one]
  calc
    _ = gaussSum θ ZMod.stdAddChar*
        (θ⁻¹ (-1)*gaussSum θ⁻¹ (ZMod.stdAddChar (N:=p))⁻¹) := by rw [hflip]
    _ = θ⁻¹ (-1)*(gaussSum θ ZMod.stdAddChar*
        gaussSum θ⁻¹ (ZMod.stdAddChar (N:=p))⁻¹) := by ring
    _ = _ := by rw [hprod,hneg]

/-- The original β evaluated as the genuine product of coefficient
inverse-character values and native Gauss sums over its three indices.
Math Workspace anchor: h-f0f9620df80e3f4e -/
noncomputable def diagonalCurveBeta (p : ℕ) [Fact (Nat.Prime p)]
    (a : Fin 3 → ZMod p) (f : Fin 3 → MulChar (ZMod p) ℂ) : ℂ :=
  (∏ i,(f i)⁻¹ (a i)*gaussSum (f i) ZMod.stdAddChar)/(p:ℂ)

/-- The original reciprocal-root parameter with r=3 parity.
Math Workspace anchor: h-f0f9620df80e3f4e -/
noncomputable def diagonalCurveAlpha (p : ℕ) [Fact (Nat.Prime p)]
    (a : Fin 3 → ZMod p) (f : Fin 3 → MulChar (ZMod p) ℂ) : ℂ :=
  (-1:ℂ)^3*diagonalCurveBeta p a f

/-- Evaluate the actual coefficient weights at (1,1,−t), with the
third tuple member chosen by the product-one condition.
Math Workspace anchor: h-f0f9620df80e3f4e -/
theorem diagonalCurve_beta_expand (p : ℕ) [Fact (Nat.Prime p)]
    (t : ZMod p) (χ η : MulChar (ZMod p) ℂ) :
    diagonalCurveBeta p (diagonalCurveCoefficients p t) (diagonalCurveCharacters p χ η)=
      (χ*η) (-t)*gaussSum χ ZMod.stdAddChar*gaussSum η ZMod.stdAddChar*
      gaussSum (χ*η)⁻¹ ZMod.stdAddChar/(p:ℂ) := by
  unfold diagonalCurveBeta
  rw [Fin.prod_univ_three]
  change (χ⁻¹ (1:ZMod p)*gaussSum χ ZMod.stdAddChar)*
    (η⁻¹ (1:ZMod p)*gaussSum η ZMod.stdAddChar)*
    (((χ*η)⁻¹)⁻¹ (-t)*gaussSum (χ*η)⁻¹ ZMod.stdAddChar)/(p:ℂ)=_
  simp only [map_one,one_mul,inv_inv]
  ring

/-- The original β identity, using the genuine Jacobi product
formula and same-character Gauss inverse product. The product
character must be nontrivial, as in the original source.
Math Workspace anchor: h-f0f9620df80e3f4e -/
theorem diagonalCurve_beta_jacobi (p : ℕ) [Fact (Nat.Prime p)]
    (t : ZMod p) (χ η : MulChar (ZMod p) ℂ) (hθη : χ*η≠1) :
    diagonalCurveBeta p (diagonalCurveCoefficients p t) (diagonalCurveCharacters p χ η)=
      (χ*η) t*jacobiSum χ η := by
  have hp : (p:ℂ)≠0 := by
    exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  calc
    _ = ((χ*η) (-t)*jacobiSum χ η)*
        (gaussSum (χ*η) ZMod.stdAddChar*gaussSum (χ*η)⁻¹ ZMod.stdAddChar)/(p:ℂ) := by
      rw [diagonalCurve_beta_expand]
      calc
        _ = (χ*η) (-t)*(gaussSum χ ZMod.stdAddChar*gaussSum η ZMod.stdAddChar)*
            gaussSum (χ*η)⁻¹ ZMod.stdAddChar/(p:ℂ) := by ring
        _ = _ := by
          rw [←jacobiSum_mul_nontrivial hθη (ZMod.stdAddChar (N:=p))]
          ring
    _ = (((χ*η) (-t)*jacobiSum χ η)*(χ*η) (-1))*(p:ℂ)/(p:ℂ) := by
      rw [diagonalCurve_gauss_inverse_product p _ hθη]
      ring
    _ = (χ*η) (-t)*jacobiSum χ η*(χ*η) (-1) := mul_div_cancel_right₀ _ hp
    _ = ((χ*η) (-1))^2*(χ*η) t*jacobiSum χ η := by
      rw [show -t=(-1)*t by ring,map_mul]
      ring
    _ = _ := by rw [diagonalCurve_neg_one_square,one_mul]

/-- The original odd-parity α is exactly the Fermat Jacobi factor
with the source's minus sign.
Math Workspace anchor: h-f0f9620df80e3f4e -/
theorem diagonalCurve_alpha_jacobi (p : ℕ) [Fact (Nat.Prime p)]
    (t : ZMod p) (χ η : MulChar (ZMod p) ℂ) (hθη : χ*η≠1) :
    diagonalCurveAlpha p (diagonalCurveCoefficients p t) (diagonalCurveCharacters p χ η)=
      -((χ*η) t)*jacobiSum χ η := by
  unfold diagonalCurveAlpha
  rw [diagonalCurve_beta_jacobi p t χ η hθη]
  ring

/-- The exact identity with the already defined Fermat reciprocal
root expression; that native definition is the same for these two
characters. This does not invoke any all-extension lifting theorem.
Math Workspace anchor: h-f0f9620df80e3f4e -/
theorem diagonalCurve_alpha_fermat (p : ℕ) [Fact (Nat.Prime p)]
    (t : ZMod p) (χ η : MulChar (ZMod p) ℂ) (hθη : χ*η≠1) :
    diagonalCurveAlpha p (diagonalCurveCoefficients p t) (diagonalCurveCharacters p χ η)=
      quarticFermatAlpha t χ η :=
  diagonalCurve_alpha_jacobi p t χ η hθη

#check diagonalCurveCoefficients
#print axioms diagonalCurveCoefficients
#check diagonalCurve_coefficients_nonzero
#print axioms diagonalCurve_coefficients_nonzero
#check diagonalCurveCharacters
#print axioms diagonalCurveCharacters
#check diagonalCurve_third_unique
#print axioms diagonalCurve_third_unique
#check diagonalCurve_tuple_valid
#print axioms diagonalCurve_tuple_valid
#check diagonalCurve_third_conjugate
#print axioms diagonalCurve_third_conjugate
#check diagonalCurve_neg_one_square
#print axioms diagonalCurve_neg_one_square
#check diagonalCurve_gauss_inverse_product
#print axioms diagonalCurve_gauss_inverse_product
#check diagonalCurveBeta
#print axioms diagonalCurveBeta
#check diagonalCurveAlpha
#print axioms diagonalCurveAlpha
#check diagonalCurve_beta_expand
#print axioms diagonalCurve_beta_expand
#check diagonalCurve_beta_jacobi
#print axioms diagonalCurve_beta_jacobi
#check diagonalCurve_alpha_jacobi
#print axioms diagonalCurve_alpha_jacobi
#check diagonalCurve_alpha_fermat
#print axioms diagonalCurve_alpha_fermat

end MathLibrary.ClassicalNumberTheory
