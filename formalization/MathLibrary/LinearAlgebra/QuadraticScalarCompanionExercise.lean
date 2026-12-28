import MathLibrary.LinearAlgebra.CompanionPencilLinearization
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped BigOperators Polynomial

/-- Math Workspace anchor: h-c4d082aa784bb5ac
The coefficients of the scalar quadratic regarded as a 1 by 1 matrix polynomial. -/
noncomputable def quadraticScalarCoefficients : Fin 3 → Matrix (Fin 1) (Fin 1) ℂ := ![!![5], !![2], !![1]]

/-- Math Workspace anchor: h-c4d082aa784bb5ac
The ordinary scalar companion matrix. -/
def quadraticScalarCompanion : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -5, -2]

/-- Math Workspace anchor: h-a75a88821808f370
In the single coordinate in each block, the actual companion pencil is zI minus the
explicit companion matrix. -/
theorem quadraticScalarCompanion_pencil (z : ℂ) (u : Fin 2 → ℂ) :
    (fun i => companionPencilAction quadraticScalarCoefficients z (fun j _ => u j) i 0) =
      (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - quadraticScalarCompanion).mulVec u := by
  funext i
  fin_cases i
  · change z * u 0 - u 1 = _
    norm_num [quadraticScalarCompanion, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, sub_eq_add_neg]
  · change ((∑ j : Fin 1,
        (quadraticScalarCoefficients j.castSucc.castSucc).mulVec (fun _ => u j.castSucc)) +
        (quadraticScalarCoefficients (Fin.last 1).castSucc + z • quadraticScalarCoefficients (Fin.last 2)).mulVec
          (fun _ => u (Fin.last 1))) (0 : Fin 1) = _
    have h₀ : quadraticScalarCoefficients 0 = !![5] := rfl
    have h₁ : quadraticScalarCoefficients 1 = !![2] := rfl
    have h₂ : quadraticScalarCoefficients (Fin.last 2) = !![1] := rfl
    norm_num [Fin.sum_univ_one, Fin.sum_univ_two, h₀, h₁, h₂, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply,
      quadraticScalarCompanion, show (Fin.last 1 : Fin 2) = 1 from rfl]
    all_goals simp [add_comm]

/-- Math Workspace anchor: h-a75a88821808f370
The determinant polynomial has the claimed completed-square form. -/
theorem quadraticScalarCompanion_det (z : ℂ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - quadraticScalarCompanion).det = z ^ 2 + 2 * z + 5 ∧
      z ^ 2 + 2 * z + 5 = (z + 1) ^ 2 + 4 := by
  constructor
  · rw [Matrix.det_fin_two]
    norm_num [quadraticScalarCompanion, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    ring
  · ring

/-- Math Workspace anchor: h-c4d082aa784bb5ac
The displayed two complex numbers are exactly the roots of the actual finite determinant. -/
theorem quadraticScalarCompanion_roots (z : ℂ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - quadraticScalarCompanion).det = 0 ↔
      z = -1 + 2 * Complex.I ∨ z = -1 - 2 * Complex.I := by
  rw [(quadraticScalarCompanion_det z).1, (quadraticScalarCompanion_det z).2]
  have hf : (z - (-1 + 2 * Complex.I)) * (z - (-1 - 2 * Complex.I)) = (z + 1) ^ 2 + 4 := by
    calc
      _ = (z + 1) ^ 2 - 4 * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [← hf, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Math Workspace anchor: h-a75a88821808f370
Each stated root has the actual nonzero geometric-chain eigenvector, and every vector of its
ordinary eigenspace is a multiple of that vector. -/
theorem quadraticScalarCompanion_eigenspace (z : ℂ)
    (hz : z = -1 + 2 * Complex.I ∨ z = -1 - 2 * Complex.I) :
    ![1, z] ≠ 0 ∧ ∀ u : Fin 2 → ℂ,
      quadraticScalarCompanion.mulVec u = z • u ↔ ∃ c : ℂ, u = c • ![1, z] := by
  have hp : z ^ 2 + 2 * z + 5 = 0 := by
    rw [← (quadraticScalarCompanion_det z).1]
    exact (quadraticScalarCompanion_roots z).mpr hz
  have hv : quadraticScalarCompanion.mulVec ![1, z] = z • ![1, z] := by
    funext i
    fin_cases i
    · norm_num [quadraticScalarCompanion, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · norm_num [quadraticScalarCompanion, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -hp
  refine ⟨fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h (0 : Fin 2)), ?_⟩
  intro u
  constructor
  · intro hu
    have he : u 1 = z * u 0 := by
      simpa [quadraticScalarCompanion, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hu (0 : Fin 2)
    refine ⟨u 0, ?_⟩
    funext i
    fin_cases i
    · simp
    · simp [he, mul_comm]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, hv, smul_smul, smul_smul, mul_comm c z]

/-- Math Workspace anchor: h-a75a88821808f370
The two displayed eigenvectors are linearly independent. -/
theorem quadraticScalarCompanion_eigenvectors_independent :
    LinearIndependent ℂ
      (![![1, -1 + 2 * Complex.I], ![1, -1 - 2 * Complex.I]] : Fin 2 → Fin 2 → ℂ) := by
  let V : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; -1 + 2 * Complex.I, -1 - 2 * Complex.I]
  have hd : V.det = -4 * Complex.I := by
    rw [Matrix.det_fin_two]
    change 1 * (-1 - 2 * Complex.I) - 1 * (-1 + 2 * Complex.I) = -4 * Complex.I
    ring
  have hn : V.det ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have h := Matrix.linearIndependent_cols_of_det_ne_zero hn
  convert h using 1
  funext j i
  fin_cases j <;> fin_cases i <;> rfl

end MathLibrary.LinearAlgebra
