import MathLibrary.InvariantTheory.BinaryCubicHessian
import Mathlib.Data.Complex.Basic

namespace MathLibrary.InvariantTheory

open scoped Matrix
open MvPolynomial

noncomputable section

/-- Math Workspace anchor: h-8d8833d9c0d88737

For x³ + y³ the normalized Hessian is 9xy, and its two discriminant values
give the prescribed multiplier −3. -/
theorem binaryCubic_hessian_sum_of_cubes_example :
    let f : MvPolynomial (Fin 2) ℂ := X 0 ^ 3 + X 1 ^ 3
    binaryCubicHessian f = binaryQuadraticOfCoefficients 0 9 0 ∧
      binaryQuadraticDiscriminant (binaryCubicHessian f) = 81 ∧
      binaryCubicDiscriminant f = -27 ∧
      binaryQuadraticDiscriminant (binaryCubicHessian f) = -3 * binaryCubicDiscriminant f := by
  dsimp only
  let c : Cubic ℂ := ⟨1, 0, 0, 1⟩
  have hc : binaryCubicOfCoefficients c = X 0 ^ 3 + X 1 ^ 3 := by
    simp [c, binaryCubic_ofCoefficients_eq]
  rw [← hc]
  have hH : binaryCubicHessian (binaryCubicOfCoefficients c) =
      binaryQuadraticOfCoefficients 0 9 0 := by
    rw [binaryCubicHessian, binaryCubic_coefficients_ofCoefficients]
    norm_num [c]
  refine ⟨hH, ?_, ?_, binaryCubicHessian_discriminant _⟩
  · rw [hH, binaryQuadraticDiscriminant_ofCoefficients]
    norm_num
  · rw [binaryCubic_discriminant_ofCoefficients]
    norm_num [Cubic.discr, c]

/-- Math Workspace anchor: h-8d8833d9c0d88737

For x²y and x³ the ordinary discriminants of the Hessians both vanish, while the
actual Hessians are distinct: the first is −x² and the second is zero. -/
theorem binaryCubic_hessian_double_and_triple_example :
    let double : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 * X 1
    let triple : MvPolynomial (Fin 2) ℂ := X 0 ^ 3
    binaryCubicHessian double = binaryQuadraticOfCoefficients (-1) 0 0 ∧
      binaryCubicHessian triple = 0 ∧
      binaryQuadraticDiscriminant (binaryCubicHessian double) = 0 ∧
      binaryQuadraticDiscriminant (binaryCubicHessian triple) = 0 ∧
      binaryCubicHessian double ≠ binaryCubicHessian triple := by
  dsimp only
  let c : Cubic ℂ := ⟨0, 1, 0, 0⟩
  let d : Cubic ℂ := ⟨1, 0, 0, 0⟩
  have hc : binaryCubicOfCoefficients c = X 0 ^ 2 * X 1 := by
    simp [c, binaryCubic_ofCoefficients_eq]
  have hd : binaryCubicOfCoefficients d = X 0 ^ 3 := by
    simp [d, binaryCubic_ofCoefficients_eq]
  rw [← hc, ← hd]
  have hdouble : binaryCubicHessian (binaryCubicOfCoefficients c) =
      binaryQuadraticOfCoefficients (-1) 0 0 := by
    rw [binaryCubicHessian, binaryCubic_coefficients_ofCoefficients]
    norm_num [c]
  have htriple : binaryCubicHessian (binaryCubicOfCoefficients d) = 0 := by
    apply QuadraticMap.ext
    intro z
    rw [binaryCubicHessian, binaryCubic_coefficients_ofCoefficients, binaryQuadraticOfCoefficients_apply]
    simp [d]
  refine ⟨hdouble, htriple, ?_, ?_, ?_⟩
  · rw [hdouble, binaryQuadraticDiscriminant_ofCoefficients]
    norm_num
  · rw [htriple]
    simp [binaryQuadraticDiscriminant]
  · rw [hdouble, htriple]
    intro h
    have hval : binaryQuadraticOfCoefficients (-1) 0 0 (![1, 0] : Fin 2 → ℂ) = 0 :=
      congrArg (fun q : BinaryQuadraticForm ℂ => q ![1, 0]) h
    rw [binaryQuadraticOfCoefficients_apply] at hval
    norm_num at hval

end

end MathLibrary.InvariantTheory
