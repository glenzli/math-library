import MathLibrary.LinearAlgebra.MatrixSignPolynomial
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial Submodule
open scoped Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem shifted_nilpotent_eigenvalue_eq (μ : ℂ) (N : Matrix ι ι ℂ) (hN : IsNilpotent N)
    {z : ℂ} (hz : Module.End.HasEigenvalue (μ • 1 + N).mulVecLin z) : z = μ := by
  let A : Matrix ι ι ℂ := μ • 1 + N
  obtain ⟨k,hk⟩ := hN
  have hRoot : (minpoly ℂ A).IsRoot z := by
    rw [← minpoly.algEquiv_eq Matrix.toLinAlgEquiv' A]
    exact Module.End.isRoot_of_hasEigenvalue hz
  have hAnn : aeval A ((X - C μ) ^ k) = 0 := by
    rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    change (μ • (1 : Matrix ι ι ℂ) + N - μ • 1) ^ k = 0
    rw [add_sub_cancel_left,hk]
  have hDvd : X - C z ∣ (X - C μ) ^ k :=
    (dvd_iff_isRoot.mpr hRoot).trans (minpoly.dvd ℂ A hAnn)
  have hZero : (z - μ) ^ k = 0 := by
    simpa only [Polynomial.IsRoot, eval_pow, eval_sub, eval_X, eval_C] using dvd_iff_isRoot.mp hDvd
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hZero)

private theorem shifted_nilpotent_genEigenspace_top (μ : ℂ) (N : Matrix ι ι ℂ)
    (k : ℕ) (hk : N ^ k = 0) :
    Module.End.genEigenspace (μ • 1 + N).mulVecLin μ k = ⊤ := by
  let A : Matrix ι ι ℂ := μ • 1 + N
  have hPow : (A.mulVecLin - μ • 1) ^ k = 0 := by
    change (Matrix.toLinAlgEquiv' A - μ • 1) ^ k = 0
    rw [← map_one Matrix.toLinAlgEquiv', ← map_smul Matrix.toLinAlgEquiv',
      ← map_sub Matrix.toLinAlgEquiv', ← map_pow Matrix.toLinAlgEquiv']
    change Matrix.toLinAlgEquiv' ((μ • 1 + N - μ • 1) ^ k) = 0
    rw [add_sub_cancel_left,hk,map_zero]
  change Module.End.genEigenspace A.mulVecLin μ k = ⊤
  rw [Module.End.genEigenspace_nat,hPow,LinearMap.ker_zero]

/-- A negative spectral shift of a nilpotent matrix has no eigenvalue on the imaginary axis.
Math Workspace anchor: h-b6c93871850f38b1 -/
theorem negative_shifted_nilpotent_off_axis (μ : ℂ) (N : Matrix ι ι ℂ)
    (hμ : μ.re < 0) (hN : IsNilpotent N) (z : ℂ)
    (hz : Module.End.HasEigenvalue (μ • 1 + N).mulVecLin z) : z.re ≠ 0 := by
  rw [shifted_nilpotent_eigenvalue_eq μ N hN hz]
  exact hμ.ne

/-- A single left-half-plane Jordan block has the actual sign −I. The argument also applies to
any nilpotent tail and proves that its generalized spectral space is the whole space.
Math Workspace anchor: h-b6c93871850f38b1 -/
theorem negative_shifted_nilpotent_sign [Nonempty ι] (μ : ℂ) (N : Matrix ι ι ℂ)
    (hμ : μ.re < 0) (hN : IsNilpotent N) :
    let A : Matrix ι ι ℂ := μ • 1 + N
    (∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z ↔ z = μ) ∧
      Module.End.maxGenEigenspace A.mulVecLin μ = ⊤ ∧
      matrix_sign_positive_space A = ⊥ ∧ matrix_sign_negative_space A = ⊤ ∧
      MatrixSignMinpolyResidues A (C (-1 : ℂ)) ∧
      matrix_sign A (negative_shifted_nilpotent_off_axis μ N hμ hN) = -1 ∧
      aeval A (C (-1 : ℂ)) = matrix_sign A (negative_shifted_nilpotent_off_axis μ N hμ hN) := by
  intro A
  have hTail := hN
  obtain ⟨k,hk⟩ := hTail
  have hFinite : Module.End.genEigenspace A.mulVecLin μ k = ⊤ :=
    shifted_nilpotent_genEigenspace_top μ N k hk
  have hEig : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z ↔ z = μ := by
    intro z
    refine ⟨shifted_nilpotent_eigenvalue_eq μ N hN, ?_⟩
    intro hz
    rw [hz]
    apply Module.End.hasEigenvalue_of_hasGenEigenvalue (k := k)
    change Module.End.genEigenspace A.mulVecLin μ k ≠ ⊥
    rw [hFinite]
    exact top_ne_bot
  have hAll : Module.End.maxGenEigenspace A.mulVecLin μ = ⊤ := by
    apply top_unique
    rw [← hFinite]
    exact Module.End.genEigenspace_le_maximal _ _ _
  have hMinus : matrix_sign_negative_space A = ⊤ := by
    apply top_unique
    rw [← hAll]
    exact le_iSup_of_le μ (le_iSup_of_le hμ le_rfl)
  have hPlus : matrix_sign_positive_space A = ⊥ := by
    have hDisj := (matrix_sign_spaces_isCompl A (negative_shifted_nilpotent_off_axis μ N hμ hN)).disjoint
    rw [disjoint_iff_inf_le,hMinus,inf_top_eq] at hDisj
    exact bot_unique hDisj
  have hResidues : MatrixSignMinpolyResidues A (C (-1 : ℂ)) := by
    intro z hz
    have hRoot : (minpoly ℂ A.mulVecLin).IsRoot z := by
      change (minpoly ℂ (Matrix.toLinAlgEquiv' A)).IsRoot z
      rwa [minpoly.algEquiv_eq Matrix.toLinAlgEquiv' A]
    have hzμ := (hEig z).mp (Module.End.hasEigenvalue_of_isRoot hRoot)
    subst z
    simp [matrix_sign_polynomial_value,not_lt_of_gt hμ]
  let hAxis := negative_shifted_nilpotent_off_axis μ N hμ hN
  have hAct : matrix_sign_operator A hAxis = -1 := by
    apply LinearMap.ext
    intro x
    exact (matrix_sign_operator_action A hAxis).2 x (by rw [hMinus]; trivial)
  refine ⟨hEig,hAll,hPlus,hMinus,hResidues,?_,
    matrix_sign_aeval_eq_of_minpoly_residues A hAxis hResidues⟩
  change matrix_sign A hAxis = -1
  rw [matrix_sign,hAct,map_neg,map_one]

end MathLibrary.LinearAlgebra
