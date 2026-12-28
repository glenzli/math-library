import MathLibrary.LinearAlgebra.RightHalfPlaneMatrixNewton

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Filter Matrix Set
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Math Workspace anchor: h-1ec44eb58ae5fad2
The actual Newton square-root iteration, with initial matrix the identity. -/
noncomputable def matrix_square_root_newton_iterate (A : Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | j + 1 =>
    let X := matrix_square_root_newton_iterate A j
    (2 : ℂ)⁻¹ • (X + X⁻¹ * A)

private theorem matrix_inverse_preserves_right_half_plane (S : Matrix ι ι ℂ)
    (hS : spectrum ℂ S ⊆ {z | 0 < z.re}) :
    IsUnit S ∧ spectrum ℂ S⁻¹ ⊆ {z | 0 < z.re} := by
  have hZero : (0 : ℂ) ∉ spectrum ℂ S := by
    intro h
    have hRe := hS h
    change 0 < (0 : ℂ).re at hRe
    norm_num at hRe
  have hUnit : IsUnit S := spectrum.isUnit_of_zero_notMem ℂ hZero
  refine ⟨hUnit, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := by
    intro he
    subst z
    exact (spectrum.zero_notMem ℂ (Matrix.isUnit_nonsing_inv_iff.mpr hUnit)) hz
  have hUnitSpec : z ∈ spectrum ℂ (↑hUnit.unit⁻¹ : Matrix ι ι ℂ) := by
    rw [Matrix.coe_units_inv, hUnit.unit_spec]
    exact hz
  have hOriginal : z⁻¹ ∈ spectrum ℂ S := by
    simpa only [hUnit.unit_spec] using (spectrum.inv₀_mem_iff (a := hUnit.unit)).mpr hUnitSpec
  change 0 < z.re
  rw [← inv_inv z, Complex.inv_re]
  exact div_pos (hS hOriginal) (Complex.normSq_pos.mpr (inv_ne_zero hz0))

private theorem commute_matrix_nonsing_inverse {S Y : Matrix ι ι ℂ}
    (hSY : Commute S Y) (hY : IsUnit Y) : Commute S Y⁻¹ := by
  letI : Invertible Y := hY.invertible
  rw [← Matrix.invOf_eq_nonsing_inv]
  exact hSY.invOf_right

/-- Math Workspace anchor: h-1ec44eb58ae5fad2
Normalize the actual square-root recurrence by the given right-half-plane square root.
The iterates are units, commute with the square root and the original matrix, and converge
to the square root. -/
theorem matrix_square_root_newton_converges (A S : Matrix ι ι ℂ)
    (hSquare : S ^ 2 = A) (hS : spectrum ℂ S ⊆ {z | 0 < z.re}) :
    let X := matrix_square_root_newton_iterate A
    (∀ j, IsUnit (X j) ∧ Commute (X j) S ∧ Commute (X j) A) ∧
      (∀ j, X j = S * matrix_sign_newton_iterate S⁻¹ j) ∧
      Tendsto X atTop (𝓝 S) := by
  intro X
  let Y := matrix_sign_newton_iterate S⁻¹
  obtain ⟨hSUnit, hInvSpectrum⟩ := matrix_inverse_preserves_right_half_plane S hS
  obtain ⟨hY, hYLimit⟩ := matrix_newton_right_half_plane S⁻¹ hInvSpectrum
  have hYUnit (j : ℕ) : IsUnit (Y j) := (hY j).1
  have hYS (j : ℕ) : Commute S (Y j) := by
    induction j with
    | zero => exact commute_matrix_nonsing_inverse (Commute.refl S) hSUnit
    | succ j ih =>
      change Commute S ((2 : ℂ)⁻¹ • (Y j + (Y j)⁻¹))
      exact (ih.add_right (commute_matrix_nonsing_inverse ih (hYUnit j))).smul_right _
  have hS2 : S * S = A := by simpa only [pow_two] using hSquare
  have hInverseStep (j : ℕ) : (S * Y j)⁻¹ * A = S * (Y j)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, ← hS2,
      Matrix.nonsing_inv_mul_cancel_left S S ((Matrix.isUnit_iff_isUnit_det S).mp hSUnit)]
    exact (commute_matrix_nonsing_inverse (hYS j) (hYUnit j)).eq.symm
  have hNormalization (j : ℕ) : X j = S * Y j := by
    induction j with
    | zero =>
      change 1 = S * S⁻¹
      exact (Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hSUnit)).symm
    | succ j ih =>
      change (2 : ℂ)⁻¹ • (X j + (X j)⁻¹ * A) = S * ((2 : ℂ)⁻¹ • (Y j + (Y j)⁻¹))
      rw [ih, hInverseStep, Matrix.mul_smul, mul_add]
  refine ⟨?_, hNormalization, ?_⟩
  · intro j
    rw [hNormalization]
    have hSX : Commute S (S * Y j) := (Commute.refl S).mul_right (hYS j)
    refine ⟨hSUnit.mul (hYUnit j), hSX.symm, ?_⟩
    rw [← hSquare]
    exact hSX.symm.pow_right 2
  · rw [show X = fun j => S * Y j from funext hNormalization]
    have hScaled : Tendsto (fun j => S * Y j) atTop (𝓝 (S * 1)) :=
      tendsto_const_nhds.mul hYLimit
    simpa only [mul_one] using hScaled

end MathLibrary.LinearAlgebra
