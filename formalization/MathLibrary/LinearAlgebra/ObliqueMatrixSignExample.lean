import MathLibrary.LinearAlgebra.MatrixSignPolynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped Polynomial

/-- The exact nonnormal matrix in the textbook's oblique-projection example.
Math Workspace anchor: h-1d6da214acc7f68f -/
noncomputable def matrix_sign_oblique_example : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 0, -1]

private theorem oblique_example_charpoly :
    matrix_sign_oblique_example.charpoly = (X - C (2 : ℂ)) * (X - C (-1 : ℂ)) := by
  rw [Matrix.charpoly_fin_two]
  norm_num [matrix_sign_oblique_example, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
  rw [show C (2 : ℂ) = (2 : ℂ[X]) by
    simpa only [map_one, one_add_one_eq_two] using (map_add (C : ℂ →+* ℂ[X]) 1 1)]
  ring

/-- The spectrum of the actual triangular example consists of 2 and −1.
Math Workspace anchor: h-1d6da214acc7f68f -/
theorem matrix_sign_oblique_spectrum (z : ℂ) :
    z ∈ spectrum ℂ matrix_sign_oblique_example ↔ z = 2 ∨ z = -1 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, oblique_example_charpoly]
  simp [Polynomial.IsRoot, mul_eq_zero, sub_eq_zero, ← eq_neg_iff_add_eq_zero]

private theorem oblique_example_has_eigenvalue (z : ℂ) :
    Module.End.HasEigenvalue matrix_sign_oblique_example.mulVecLin z ↔ z = 2 ∨ z = -1 := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum]
  change z ∈ spectrum ℂ (Matrix.toLinAlgEquiv' matrix_sign_oblique_example) ↔ _
  rw [AlgEquiv.spectrum_eq, matrix_sign_oblique_spectrum]

/-- The example avoids the imaginary axis for the actual matrix sign interface.
Math Workspace anchor: h-1d6da214acc7f68f -/
theorem matrix_sign_oblique_off_axis (z : ℂ)
    (hz : Module.End.HasEigenvalue matrix_sign_oblique_example.mulVecLin z) : z.re ≠ 0 := by
  rcases (oblique_example_has_eigenvalue z).mp hz with rfl | rfl <;> norm_num

/-- Both of the simple eigenvalues occur in the example's actual minimal polynomial.
Math Workspace anchor: h-1d6da214acc7f68f -/
theorem matrix_sign_oblique_minpoly :
    minpoly ℂ matrix_sign_oblique_example = (X - C (2 : ℂ)) * (X - C (-1 : ℂ)) := by
  let A := matrix_sign_oblique_example
  have hMonic : (minpoly ℂ A).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral A)
  have hRoot (z : ℂ) (hz : z = 2 ∨ z = -1) : (minpoly ℂ A).IsRoot z := by
    rw [← minpoly.algEquiv_eq Matrix.toLinAlgEquiv' A]
    exact Module.End.isRoot_of_hasEigenvalue ((oblique_example_has_eigenvalue z).mpr hz)
  have hCo : IsCoprime (X - C (2 : ℂ)) (X - C (-1 : ℂ)) :=
    isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) - (-1) ≠ 0))
  have hDvd := hCo.mul_dvd (dvd_iff_isRoot.2 (hRoot 2 (Or.inl rfl)))
    (dvd_iff_isRoot.2 (hRoot (-1) (Or.inr rfl)))
  have hD : A.charpoly ∣ minpoly ℂ A := by simpa only [A,oblique_example_charpoly] using hDvd
  have hChar : minpoly ℂ A = A.charpoly := eq_of_monic_of_dvd_of_natDegree_le A.charpoly_monic
    hMonic hD (natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A) A.charpoly_monic.ne_zero)
  exact hChar.trans oblique_example_charpoly

/-- The linear interpolant (2z−1)/3 used to construct the actual sign in the example.
Math Workspace anchor: h-1d6da214acc7f68f -/
noncomputable def matrix_sign_oblique_interpolant : ℂ[X] := C (1 / 3 : ℂ) * (C (2 : ℂ) * X - 1)

private theorem oblique_example_residues :
    MatrixSignMinpolyResidues matrix_sign_oblique_example matrix_sign_oblique_interpolant := by
  classical
  intro z hz
  have hZero : z = 2 ∨ z = -1 := by
    rw [matrix_sign_oblique_minpoly] at hz
    simpa [Polynomial.IsRoot,mul_eq_zero,sub_eq_zero,← eq_neg_iff_add_eq_zero] using hz
  have hm : ((X - C (2 : ℂ)) * (X - C (-1 : ℂ))) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have h1 (w : ℂ) (hw : w = 2 ∨ w = -1) :
      (minpoly ℂ matrix_sign_oblique_example).rootMultiplicity w = 1 := by
    rw [matrix_sign_oblique_minpoly,rootMultiplicity_mul hm]
    simp only [rootMultiplicity_X_sub_C]
    rcases hw with rfl | rfl <;> norm_num
  rw [matrix_sign_minpoly_factor,h1 z hZero,pow_one]
  apply dvd_iff_isRoot.2
  rcases hZero with rfl | rfl <;>
    norm_num [Polynomial.IsRoot,matrix_sign_oblique_interpolant,matrix_sign_polynomial_value]

/-- The actual sign and positive spectral projector for the concrete nonnormal matrix.
The projector is idempotent and fails the Hermitian condition.
Math Workspace anchor: h-1d6da214acc7f68f -/
theorem matrix_sign_oblique_computation :
    matrix_sign_oblique_interpolant.eval 2 = 1 ∧ matrix_sign_oblique_interpolant.eval (-1) = -1 ∧
    matrix_sign matrix_sign_oblique_example matrix_sign_oblique_off_axis =
      (3 : ℂ)⁻¹ • ((2 : ℂ) • matrix_sign_oblique_example - 1) ∧
    matrix_sign matrix_sign_oblique_example matrix_sign_oblique_off_axis = !![1, 2 / 3; 0, -1] ∧
    matrix_sign_positive_projection matrix_sign_oblique_example matrix_sign_oblique_off_axis =
      !![1, 1 / 3; 0, 0] ∧
    let P := matrix_sign_positive_projection matrix_sign_oblique_example matrix_sign_oblique_off_axis
    P * P = P ∧ ¬ P.IsHermitian ∧
      LinearMap.range P.mulVecLin = matrix_sign_positive_space matrix_sign_oblique_example ∧
      LinearMap.ker P.mulVecLin = matrix_sign_negative_space matrix_sign_oblique_example := by
  have hLinear : matrix_sign matrix_sign_oblique_example matrix_sign_oblique_off_axis =
      (3 : ℂ)⁻¹ • ((2 : ℂ) • matrix_sign_oblique_example - 1) := by
    rw [← matrix_sign_aeval_eq_of_minpoly_residues _ _ oblique_example_residues,
      matrix_sign_oblique_interpolant,map_mul,map_sub,map_mul,map_one,aeval_C,aeval_C,aeval_X,
      Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      smul_mul_assoc,one_mul,one_div]
  have hS : matrix_sign matrix_sign_oblique_example matrix_sign_oblique_off_axis =
      !![1, 2 / 3; 0, -1] := by
    rw [hLinear]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [matrix_sign_oblique_example,Matrix.smul_apply,Matrix.sub_apply]
  have hP : matrix_sign_positive_projection matrix_sign_oblique_example matrix_sign_oblique_off_axis =
      !![1, 1 / 3; 0, 0] := by
    rw [matrix_sign_positive_projection,hS]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.smul_apply,Matrix.add_apply]
  have hRange := matrix_sign_projection_range_ker matrix_sign_oblique_example matrix_sign_oblique_off_axis
  refine ⟨?_,?_,hLinear,hS,hP,(matrix_sign_projection_identities _ _).1,?_,hRange.1,hRange.2.1⟩
  · norm_num [matrix_sign_oblique_interpolant]
  · norm_num [matrix_sign_oblique_interpolant]
  · rw [hP]
    intro h
    have hOff := h.apply (0 : Fin 2) (1 : Fin 2)
    norm_num at hOff

end MathLibrary.LinearAlgebra
