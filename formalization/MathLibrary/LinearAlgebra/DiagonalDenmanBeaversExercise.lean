import MathLibrary.LinearAlgebra.PrincipalSquareRootExistenceUniqueness
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace MathLibrary.LinearAlgebra

open Matrix Filter
open scoped Ring Topology

local notation "D" => @Matrix.diagonal (Fin 2) ℂ _ _
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-- The actual paired iteration for the given diagonal matrix has explicit first
iterates and two mutually inverse diagonal limits.
Math Workspace anchor: h-2f32d3ea89ec81a7 -/
theorem diagonal_denman_beavers_exercise :
    let A := D ![4, 9]
    let S := D ![2, 3]
    let T := D ![1 / 2, 1 / 3]
    let Y := fun j => (denmanBeaversPair A j).1
    let Z := fun j => (denmanBeaversPair A j).2
    Y 0 = A ∧ Z 0 = 1 ∧ Y 1 = D ![5 / 2, 5] ∧ Z 1 = D ![5 / 8, 5 / 9] ∧
      S ^ 2 = A ∧ (∀ z ∈ spectrum ℂ S, 0 < z.re) ∧
      T = S⁻¹ ∧ S * T = 1 ∧ T * S = 1 ∧
      Tendsto Y atTop (𝓝 S) ∧ Tendsto Z atTop (𝓝 T) ∧
      (∀ j, ∃ y z : Fin 2 → ℂ, Y j = diagonal y ∧ Z j = diagonal z) ∧
      (∀ j, Y j = A * Z j) ∧ S = A * T := by
  intro A S T Y Z
  have hSquare : S ^ 2 = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, A, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hST : S * T = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, T, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hTS : T * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, T, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hT : T = S⁻¹ := (Matrix.inv_eq_right_inv hST).symm
  have hAInv : A⁻¹ = D ![1 / 4, 1 / 9] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hIInv : (1 : M)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one (1 : M))
  have hY₁ : Y 1 = D ![5 / 2, 5] := by
    change (2 : ℂ)⁻¹ • (A + (1 : M)⁻¹) = _
    rw [hIInv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.one_apply]
  have hZ₁ : Z 1 = D ![5 / 8, 5 / 9] := by
    change (2 : ℂ)⁻¹ • ((1 : M) + A⁻¹) = _
    rw [hAInv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  have hASpectrum (z : ℂ) (hz : z ∈ spectrum ℂ A) : 0 < z.re := by
    change z ∈ spectrum ℂ (D ![4, 9]) at hz
    rw [spectrum_diagonal] at hz
    obtain ⟨i, rfl⟩ := hz
    fin_cases i <;> norm_num
  have hSSpectrum (z : ℂ) (hz : z ∈ spectrum ℂ S) : 0 < z.re := by
    change z ∈ spectrum ℂ (D ![2, 3]) at hz
    rw [spectrum_diagonal] at hz
    obtain ⟨i, rfl⟩ := hz
    fin_cases i <;> norm_num
  have hAxis : Disjoint (spectrum ℂ A) {z : ℂ | z.im = 0 ∧ z.re ≤ 0} :=
    Set.disjoint_left.mpr fun z hz hBad => (not_lt_of_ge hBad.2) (hASpectrum z hz)
  obtain ⟨hUnits, R, hRSquare, hRSpectrum, hYLimit, hZLimit⟩ :=
    denman_beavers_converges_principal_square_root A (fun z hz _ => hASpectrum z hz)
  obtain ⟨U, _, hUnique⟩ := principal_square_root_exists_unique A hAxis
  have hRS : R = S := (hUnique R ⟨hRSquare, hRSpectrum⟩).trans (hUnique S ⟨hSquare, hSSpectrum⟩).symm
  have hY : Tendsto Y atTop (𝓝 S) := by simpa only [Y, hRS] using hYLimit
  have hZ : Tendsto Z atTop (𝓝 T) := by simpa only [Z, hRS, ← hT] using hZLimit
  have hDiagonal (j : ℕ) : ∃ y z : Fin 2 → ℂ, Y j = D y ∧ Z j = D z := by
    induction j with
    | zero => exact ⟨![4, 9], 1, rfl, Matrix.diagonal_one'.symm⟩
    | succ j ih =>
      obtain ⟨y, z, hy, hz⟩ := ih
      refine ⟨(2 : ℂ)⁻¹ • (y + z⁻¹ʳ), (2 : ℂ)⁻¹ • (z + y⁻¹ʳ), ?_, ?_⟩
      · change (2 : ℂ)⁻¹ • (Y j + (Z j)⁻¹) = _
        rw [hy, hz, Matrix.inv_diagonal, Matrix.diagonal_add, Matrix.diagonal_smul, Pi.add_def]
      · change (2 : ℂ)⁻¹ • (Z j + (Y j)⁻¹) = _
        rw [hy, hz, Matrix.inv_diagonal, Matrix.diagonal_add, Matrix.diagonal_smul, Pi.add_def]
  have hAProduct : A = S * S := by simpa only [pow_two] using hSquare.symm
  have hBalance (j : ℕ) : Y j = A * Z j :=
    ((denman_beavers_invariants A S hAProduct hUnits).1 j).1
  have hLimitBalance : S = A * T := by rw [hAProduct, mul_assoc, hST, mul_one]
  exact ⟨rfl, rfl, hY₁, hZ₁, hSquare, hSSpectrum, hT, hST, hTS, hY, hZ, hDiagonal, hBalance,
    hLimitBalance⟩

end MathLibrary.LinearAlgebra
