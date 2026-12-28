import MathLibrary.LinearAlgebra.PrincipalSquareRootExistenceUniqueness
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace MathLibrary.LinearAlgebra

open Matrix Filter
open scoped Topology

local notation "M" => Matrix (Fin 1) (Fin 1) ℂ

/-- The actual one-dimensional Denman–Beavers pair at nine, including both
initial updates, its balance invariant and the two limits.
Math Workspace anchor: h-31dc2b3c80fe7205 -/
theorem scalar_denman_beavers_exercise :
    let A : M := diagonal ![9]
    let S : M := diagonal ![3]
    let T : M := !![1 / 3]
    let Y := fun j => (denmanBeaversPair A j).1
    let Z := fun j => (denmanBeaversPair A j).2
    Y 0 = A ∧ Z 0 = 1 ∧ Y 1 = !![5] ∧ Z 1 = !![5 / 9] ∧
      Y 2 = !![17 / 5] ∧ Z 2 = !![17 / 45] ∧ (∀ j, Y j = A * Z j) ∧
      Y 1 * Z 1 = !![25 / 9] ∧ Y 2 * Z 2 = !![289 / 225] ∧
      Y 1 * Z 1 ≠ 1 ∧ Y 2 * Z 2 ≠ 1 ∧
      S ^ 2 = A ∧ T = S⁻¹ ∧ Tendsto Y atTop (𝓝 S) ∧ Tendsto Z atTop (𝓝 T) ∧ S = A * T := by
  intro A S T Y Z
  have hOneInv : (1 : M)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one (1 : M))
  have hAInv : A⁻¹ = !![1 / 9] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    norm_num [A, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_one]
  have hY₁ : Y 1 = !![5] := by
    change (2 : ℂ)⁻¹ • (A + (1 : M)⁻¹) = _
    rw [hOneInv]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [A, Matrix.one_apply]
  have hZ₁ : Z 1 = !![5 / 9] := by
    change (2 : ℂ)⁻¹ • ((1 : M) + A⁻¹) = _
    rw [hAInv]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.one_apply]
  have hYInv : (Y 1)⁻¹ = !![1 / 5] := by
    apply Matrix.inv_eq_right_inv
    rw [hY₁]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_one]
  have hZInv : (Z 1)⁻¹ = !![9 / 5] := by
    apply Matrix.inv_eq_right_inv
    rw [hZ₁]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_one]
  have hY₂ : Y 2 = !![17 / 5] := by
    change (2 : ℂ)⁻¹ • (Y 1 + (Z 1)⁻¹) = _
    rw [hY₁, hZInv]
    ext i j
    fin_cases i
    fin_cases j
    norm_num
  have hZ₂ : Z 2 = !![17 / 45] := by
    change (2 : ℂ)⁻¹ • (Z 1 + (Y 1)⁻¹) = _
    rw [hZ₁, hYInv]
    ext i j
    fin_cases i
    fin_cases j
    norm_num
  have hProduct₁ : Y 1 * Z 1 = !![25 / 9] := by
    rw [hY₁, hZ₁]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_one]
  have hProduct₂ : Y 2 * Z 2 = !![289 / 225] := by
    rw [hY₂, hZ₂]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_one]
  have hNotOne₁ : Y 1 * Z 1 ≠ 1 := by
    rw [hProduct₁]
    intro h
    have hp := congrArg (fun B : M => B 0 0) h
    norm_num [Matrix.one_apply] at hp
  have hNotOne₂ : Y 2 * Z 2 ≠ 1 := by
    rw [hProduct₂]
    intro h
    have hp := congrArg (fun B : M => B 0 0) h
    norm_num [Matrix.one_apply] at hp
  have hSquare : S ^ 2 = A := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [A, S, pow_two, Matrix.mul_apply, Fin.sum_univ_one]
  have hST : S * T = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [S, T, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_one]
  have hT : T = S⁻¹ := (Matrix.inv_eq_right_inv hST).symm
  have hASpectrum (z : ℂ) (hz : z ∈ spectrum ℂ A) : 0 < z.re := by
    change z ∈ spectrum ℂ (diagonal (![9] : Fin 1 → ℂ)) at hz
    rw [spectrum_diagonal] at hz
    obtain ⟨i, rfl⟩ := hz
    fin_cases i
    norm_num
  have hSSpectrum (z : ℂ) (hz : z ∈ spectrum ℂ S) : 0 < z.re := by
    change z ∈ spectrum ℂ (diagonal (![3] : Fin 1 → ℂ)) at hz
    rw [spectrum_diagonal] at hz
    obtain ⟨i, rfl⟩ := hz
    fin_cases i
    norm_num
  have hAxis : Disjoint (spectrum ℂ A) {z : ℂ | z.im = 0 ∧ z.re ≤ 0} :=
    Set.disjoint_left.mpr fun z hz hBad => (not_lt_of_ge hBad.2) (hASpectrum z hz)
  obtain ⟨hUnits, R, hRSquare, hRSpectrum, hYLimit, hZLimit⟩ :=
    denman_beavers_converges_principal_square_root A (fun z hz _ => hASpectrum z hz)
  obtain ⟨U, _, hUnique⟩ := principal_square_root_exists_unique A hAxis
  have hRS : R = S := (hUnique R ⟨hRSquare, hRSpectrum⟩).trans (hUnique S ⟨hSquare, hSSpectrum⟩).symm
  have hY : Tendsto Y atTop (𝓝 S) := by simpa only [Y, hRS] using hYLimit
  have hZ : Tendsto Z atTop (𝓝 T) := by simpa only [Z, hRS, ← hT] using hZLimit
  have hAProduct : A = S * S := by simpa only [pow_two] using hSquare.symm
  have hBalance (j : ℕ) : Y j = A * Z j :=
    ((denman_beavers_invariants A S hAProduct hUnits).1 j).1
  have hLimitBalance : S = A * T := by rw [hAProduct, mul_assoc, hST, mul_one]
  exact ⟨rfl, rfl, hY₁, hZ₁, hY₂, hZ₂, hBalance, hProduct₁, hProduct₂,
    hNotOne₁, hNotOne₂, hSquare, hT, hY, hZ, hLimitBalance⟩

end MathLibrary.LinearAlgebra
