import MathLibrary.LinearAlgebra.SplitSpectrumMatrixNewton
import Mathlib.LinearAlgebra.Eigenspace.Matrix

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Filter Matrix Module End Set
open scoped Matrix.Norms.L2Operator Topology

private theorem opposite_diagonal_inverse (x : ℂ) (hx : x ≠ 0) :
    (Matrix.diagonal ![x, -x])⁻¹ = Matrix.diagonal ![x⁻¹, -(x⁻¹)] := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  apply Matrix.diagonal_eq_one.mpr
  funext i
  fin_cases i <;> simp [hx]

private theorem opposite_diagonal_newton_step (x : ℂ) (hx : x ≠ 0) :
    (2 : ℂ)⁻¹ • (Matrix.diagonal ![x, -x] + (Matrix.diagonal ![x, -x])⁻¹) =
      Matrix.diagonal ![(2 : ℂ)⁻¹ * (x + x⁻¹), -((2 : ℂ)⁻¹ * (x + x⁻¹))] := by
  rw [opposite_diagonal_inverse x hx, Matrix.diagonal_add]
  rw [← Matrix.diagonal_smul ((2 : ℂ)⁻¹)
    (fun i : Fin 2 => ![x, -x] i + ![x⁻¹, -x⁻¹] i)]
  rw [Matrix.diagonal_eq_diagonal_iff]
  intro i
  fin_cases i
  · rfl
  · change (2 : ℂ)⁻¹ * (-x + -(x⁻¹)) = -((2 : ℂ)⁻¹ * (x + x⁻¹))
    ring

private theorem sign_opposite_diagonal
    (hA : ∀ z : ℂ, HasEigenvalue (Matrix.diagonal ![(2 : ℂ), -2]).mulVecLin z → z.re ≠ 0) :
    matrix_sign (Matrix.diagonal ![(2 : ℂ), -2]) hA =
      Matrix.diagonal ![(1 : ℂ), -1] := by
  let A := Matrix.diagonal ![(2 : ℂ), -2]
  let b := Pi.basisFun ℂ (Fin 2)
  have hE0 : b 0 ∈ eigenspace A.mulVecLin 2 := by
    change b 0 ∈ eigenspace (Matrix.diagonal ![(2 : ℂ), -2]).toLin' 2
    exact (hasEigenvector_toLin'_diagonal ![(2 : ℂ), -2] (0 : Fin 2)).1
  have hE1 : b 1 ∈ eigenspace A.mulVecLin (-2) := by
    change b 1 ∈ eigenspace (Matrix.diagonal ![(2 : ℂ), -2]).toLin' (-2)
    exact (hasEigenvector_toLin'_diagonal ![(2 : ℂ), -2] (1 : Fin 2)).1
  have hPos : b 0 ∈ matrix_sign_positive_space A := by
    apply Submodule.mem_iSup_of_mem (2 : ℂ)
    apply Submodule.mem_iSup_of_mem (by norm_num : 0 < (2 : ℂ).re)
    exact eigenspace_le_maxGenEigenspace hE0
  have hNeg : b 1 ∈ matrix_sign_negative_space A := by
    apply Submodule.mem_iSup_of_mem (-2 : ℂ)
    apply Submodule.mem_iSup_of_mem (by norm_num : (-2 : ℂ).re < 0)
    exact eigenspace_le_maxGenEigenspace hE1
  have hOperator :
      matrix_sign_operator A hA = (Matrix.diagonal ![(1 : ℂ), -1]).toLin' := by
    apply b.ext
    intro j
    fin_cases j
    · change matrix_sign_operator A hA (b 0) = _
      rw [(matrix_sign_operator_action A hA).1 _ hPos]
      have h := (hasEigenvector_toLin'_diagonal ![(1 : ℂ), -1] (0 : Fin 2)).apply_eq_smul
      simpa only [Matrix.cons_val_zero, one_smul] using h.symm
    · change matrix_sign_operator A hA (b 1) = _
      rw [(matrix_sign_operator_action A hA).2 _ hNeg]
      have h := (hasEigenvector_toLin'_diagonal ![(1 : ℂ), -1] (1 : Fin 2)).apply_eq_smul
      simpa [b] using h.symm
  apply Matrix.toLinAlgEquiv'.injective
  rw [matrix_sign, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  exact hOperator

/-- Math Workspace anchor: h-9541bd4e2054dc59
The first two actual Newton sign iterates of diag(2,-2), their scalar diagonal
recurrence, and convergence to the spectral sign diag(1,-1). -/
theorem diagonal_sign_newton_exercise :
    let D (x : ℂ) := Matrix.diagonal ![x, -x]
    let A := D 2
    let X := matrix_sign_newton_iterate A
    let u : ℕ → ℂ := Nat.rec (2 : ℂ) (fun _ x => (2 : ℂ)⁻¹ * (x + x⁻¹))
    ∃ hA : ∀ z : ℂ, HasEigenvalue A.mulVecLin z → z.re ≠ 0,
      X 0 = A ∧ (X 0)⁻¹ = D (1 / 2) ∧ X 1 = D (5 / 4) ∧ (X 1)⁻¹ = D (4 / 5) ∧
      X 2 = D (41 / 40) ∧
      (∀ j, IsUnit (X j) ∧ X j = D (u j) ∧ u j ≠ 0) ∧
      matrix_sign A hA = D 1 ∧ Tendsto X atTop (𝓝 (D 1)) ∧ Tendsto u atTop (𝓝 1) := by
  intro D A X u
  have hA (z : ℂ) (hz : HasEigenvalue A.mulVecLin z) : z.re ≠ 0 := by
    change HasEigenvalue (Matrix.diagonal ![(2 : ℂ), -2]).toLin' z at hz
    obtain ⟨i, rfl⟩ := (hasEigenvalue_toLin'_diagonal_iff ![(2 : ℂ), -2]).mp hz
    fin_cases i <;> norm_num
  obtain ⟨hUnits, hConvergence⟩ := matrix_newton_split_spectrum A hA
  have hShape (j : ℕ) : X j = D (u j) ∧ u j ≠ 0 := by
    induction j with
    | zero => exact ⟨rfl, by change (2 : ℂ) ≠ 0; norm_num⟩
    | succ j ih =>
      have hStep : X (j + 1) = D (u (j + 1)) := by
        change (2 : ℂ)⁻¹ • (X j + (X j)⁻¹) = _
        rw [ih.1]
        exact opposite_diagonal_newton_step (u j) ih.2
      refine ⟨hStep, fun hz => ?_⟩
      have hZero : X (j + 1) = 0 := by
        rw [hStep, hz]
        simp [D]
      have hUnit : IsUnit (X (j + 1)) := hUnits (j + 1)
      rw [hZero] at hUnit
      exact not_isUnit_zero hUnit
  have hu1 : u 1 = 5 / 4 := by
    change (2 : ℂ)⁻¹ * (2 + (2 : ℂ)⁻¹) = 5 / 4
    norm_num
  have hu2 : u 2 = 41 / 40 := by
    change (2 : ℂ)⁻¹ * (u 1 + (u 1)⁻¹) = 41 / 40
    rw [hu1]
    norm_num
  have hX1 : X 1 = D (5 / 4) := (hShape 1).1.trans (congrArg D hu1)
  have hX2 : X 2 = D (41 / 40) := (hShape 2).1.trans (congrArg D hu2)
  have hInv0 : (X 0)⁻¹ = D (1 / 2) := by
    change (D 2)⁻¹ = _
    simpa only [one_div] using opposite_diagonal_inverse 2 (by norm_num)
  have hInv1 : (X 1)⁻¹ = D (4 / 5) := by
    rw [hX1]
    have hNumber : ((5 / 4 : ℂ))⁻¹ = 4 / 5 := by norm_num
    simpa only [hNumber] using opposite_diagonal_inverse (5 / 4) (by norm_num)
  have hSign : matrix_sign A hA = D 1 := sign_opposite_diagonal hA
  have hLimit : Tendsto X atTop (𝓝 (D 1)) := hSign ▸ hConvergence
  have hEntry (j : ℕ) : X j 0 0 = u j := by
    rw [(hShape j).1]
    simp [D]
  have hScalarLimit : Tendsto u atTop (𝓝 1) := by
    have hEval : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) :=
      continuous_apply_apply 0 0
    have h := hEval.continuousAt.tendsto.comp hLimit
    simpa [Function.comp_def, hEntry, D] using h
  exact ⟨hA, rfl, hInv0, hX1, hInv1, hX2, fun j => ⟨hUnits j, hShape j⟩,
    hSign, hLimit, hScalarLimit⟩

end MathLibrary.LinearAlgebra
