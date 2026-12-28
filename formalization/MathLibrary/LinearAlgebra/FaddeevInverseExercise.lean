import MathLibrary.LinearAlgebra.FaddeevLeVerrier
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Inversion from the Faddeev–LeVerrier recurrence

For the original two-by-two matrix, the first auxiliary matrix commutes with
the input and their product is five times the identity. The second coefficient
therefore determines the scaling for the actual inverse.
-/

namespace MathLibrary.LinearAlgebra

open Matrix

/-- Actual Faddeev–LeVerrier states and the two-sided inverse in Exercise 200.1.

Math Workspace anchor: h-d4e2122158f644be
-/
theorem exercise_200_1_faddeev_inverse :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 3, 1]
    let first := faddeev_leverrier_state A 1
    let second := faddeev_leverrier_state A 2
    let Y := (-((second.1)⁻¹) : ℂ) • first.2
    faddeev_leverrier_state A 0 = (1, 1) ∧ A.trace = 2 ∧
      first = (-2, !![-1, 2; 3, -1]) ∧ first.2 = A - (2 : ℂ) • 1 ∧
      A * first.2 = (5 : ℂ) • 1 ∧ (A * first.2).trace = 10 ∧ Commute A first.2 ∧
      second = (-5, 0) ∧ A.det = second.1 ∧ second.1 ≠ 0 ∧ IsUnit A ∧
      Y = (1 / 5 : ℂ) • !![-1, 2; 3, -1] ∧ A⁻¹ = Y ∧ A * Y = 1 ∧ Y * A = 1 := by
  intro A first second Y
  have hInitial : faddeev_leverrier_state A 0 = (1, 1) := rfl
  have hTrace : A.trace = 2 := by norm_num [A, Matrix.trace_fin_two]
  have hFirstForm : first = (-2, A - (2 : ℂ) • 1) := by
    change faddeev_leverrier_state A 1 = _
    rw [faddeev_leverrier_state, hInitial]
    norm_num [hTrace, sub_eq_add_neg, neg_smul]
  have hM₁ : first.2 = A - (2 : ℂ) • 1 := congrArg Prod.snd hFirstForm
  have hFirst : first = (-2, !![-1, 2; 3, -1]) := by
    rw [hFirstForm]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.one_apply, smul_eq_mul]
  have hProduct : A * first.2 = (5 : ℂ) • 1 := by
    rw [hFirst]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, smul_eq_mul]
  have hProductTrace : (A * first.2).trace = 10 := by
    rw [hProduct, Matrix.trace_smul, Matrix.trace_one]
    norm_num
  have hCommute : Commute A first.2 := by
    show A * first.2 = first.2 * A
    rw [hM₁, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hSecond : second = (-5, 0) := by
    change faddeev_leverrier_state A 2 = _
    rw [faddeev_leverrier_state]
    change (-((A * first.2).trace) / (2 : ℂ), A * first.2 +
      (-((A * first.2).trace) / (2 : ℂ)) • 1) = _
    rw [hProductTrace, hProduct, ← add_smul]
    norm_num
  have hConstant : second.1 = A.charpoly.coeff 0 :=
    (faddeev_leverrier_correct A).1 2 le_rfl
  have hDet : A.det = second.1 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, hConstant]
    norm_num
  have hNonzero : second.1 ≠ 0 := by
    rw [hSecond]
    norm_num
  have hUnit : IsUnit A :=
    A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (hDet ▸ hNonzero))
  have hEntries : Y = (1 / 5 : ℂ) • !![-1, 2; 3, -1] := by
    dsimp only [Y]
    rw [hFirst, hSecond]
    norm_num
  have hLeft : A * Y = 1 := by
    rw [show Y = (-((second.1)⁻¹) : ℂ) • first.2 from rfl,
      Matrix.mul_smul, hProduct, smul_smul, hSecond]
    norm_num
  have hCommuteY : A * Y = Y * A := by
    dsimp only [Y]
    rw [Matrix.mul_smul, Matrix.smul_mul, hCommute.eq]
  have hRight : Y * A = 1 := hCommuteY.symm.trans hLeft
  exact ⟨hInitial, hTrace, hFirst, hM₁, hProduct, hProductTrace, hCommute, hSecond, hDet,
    hNonzero, hUnit, hEntries, Matrix.inv_eq_right_inv hLeft, hLeft, hRight⟩

end MathLibrary.LinearAlgebra
