import MathLibrary.LinearAlgebra.FirstNonzeroPowerTraceExercise

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped Matrix Polynomial

/-- The first two power traces recover the characteristic coefficients and both simple
eigenvalues of the given two-dimensional matrix. The eigenbasis is ordered by those values.
Math Workspace anchor: h-95974984ad4fb7fc -/
theorem two_trace_eigenbasis_exercise (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hTrace : A.trace = 0) (hSquareTrace : (A ^ 2).trace = 8) :
    A.charpoly.coeff 1 = 0 ∧ 2 * A.charpoly.coeff 0 = -8 ∧ A.charpoly.coeff 0 = -4 ∧
      A.charpoly = X ^ 2 - C 4 ∧
      A.charpoly = (X - C (2 : ℂ)) * (X - C (-2 : ℂ)) ∧ spectrum ℂ A = {2, -2} ∧
      A.charpoly.rootMultiplicity 2 = 1 ∧ A.charpoly.rootMultiplicity (-2) = 1 ∧
      ∃ v : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ),
        A.toLin' (v 0) = (2 : ℂ) • v 0 ∧ A.toLin' (v 1) = (-2 : ℂ) • v 1 := by
  classical
  have hEarly (k : ℕ) (hPositive : 1 ≤ k) (hBefore : k < 2) :
      (A ^ k).trace = 0 := by
    obtain rfl : k = 1 := by omega
    simpa only [pow_one] using hTrace
  obtain ⟨hBinomial, _, _, μ, _, hRoots, basis, hBasis⟩ :=
    exercise_199_5_first_nonzero_power_trace A hEarly (by rw [hSquareTrace]; norm_num)
  have hPoly : A.charpoly = X ^ 2 - C 4 := by
    rw [hBinomial, hSquareTrace]
    norm_num
  have hLinear : A.charpoly.coeff 1 = 0 := by
    rw [hPoly, coeff_sub, coeff_X_pow, coeff_C]
    norm_num
  have hConst : A.charpoly.coeff 0 = -4 := by
    rw [hPoly, coeff_sub, coeff_X_pow, coeff_C]
    norm_num
  have hFactor : A.charpoly = (X - C (2 : ℂ)) * (X - C (-2 : ℂ)) := by
    rw [hPoly]
    simp only [map_ofNat, map_neg]
    ring
  have hRoot (z : ℂ) : A.charpoly.IsRoot z ↔ z = 2 ∨ z = -2 := by
    rw [hFactor]
    simp only [Polynomial.IsRoot, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
  have hSpectrum : spectrum ℂ A = {2, -2} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hRoot]
    simp
  have hMultiplicity (z : ℂ) :
      A.charpoly.rootMultiplicity z = (if z = 2 then 1 else 0) + (if z = -2 then 1 else 0) := by
    rw [hFactor, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
  let ordered : Fin 2 → ℂ := ![2, -2]
  have hOrdered : Function.Injective ordered := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [ordered] at hij
  have hIndex (i : Fin 2) : ∃ j, μ j = ordered i := by
    apply (hRoots (ordered i)).mp
    apply (hRoot _).mpr
    fin_cases i <;> norm_num [ordered]
  choose index hIndex using hIndex
  have hInjective : Function.Injective index := fun i j hij ↦
    hOrdered ((hIndex i).symm.trans ((congrArg μ hij).trans (hIndex j)))
  let order : Fin 2 ≃ Fin 2 :=
    Equiv.ofBijective index ⟨hInjective, Finite.surjective_of_injective hInjective⟩
  have hOrderedBasis (i : Fin 2) :
      A.toLin' (basis.reindex order.symm i) = ordered i • basis.reindex order.symm i := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    change A.toLin' (basis (index i)) = ordered i • basis (index i)
    rw [hBasis, hIndex]
  exact ⟨hLinear, by rw [hConst]; norm_num, hConst, hPoly, hFactor, hSpectrum,
    by rw [hMultiplicity]; norm_num, by rw [hMultiplicity]; norm_num,
    basis.reindex order.symm,
    by simpa [ordered] using hOrderedBasis 0, by simpa [ordered] using hOrderedBasis 1⟩

end MathLibrary.LinearAlgebra
