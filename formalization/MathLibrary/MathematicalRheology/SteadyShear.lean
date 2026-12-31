import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The Oldroyd–B steady shear at dimensionless rate two -/

namespace MathLibrary.MathematicalRheology

open Matrix

/-- The steady planar conformation, parameterized by the dimensionless shear rate.

Math Workspace anchor: h-6b3735d2d61c201f
-/
noncomputable def oldroydSteadyShear (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + 2 * s ^ 2, s; s, 1]

/-- The polymer contribution to the stress for a planar conformation matrix.

Math Workspace anchor: h-6b3735d2d61c201f
-/
noncomputable def oldroydPolymerStress (η τ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (η / τ) • (A - 1)

/-- At the specified shear rate, the determinant and the two stress readings
are the values of Exercise 15.1.

Math Workspace anchor: h-6b3735d2d61c201f
-/
theorem oldroyd_steady_shear_at_two (η τ g : ℝ) (hs : τ * g = 2) :
    let A := oldroydSteadyShear (τ * g)
    let stress := oldroydPolymerStress η τ A
    A = !![9, 2; 2, 1] ∧ A.det = 5 ∧
      stress 0 1 = 2 * η / τ ∧ stress 0 0 - stress 1 1 = 8 * η / τ := by
  simp only [hs, oldroydSteadyShear, oldroydPolymerStress]
  norm_num [Matrix.det_fin_two_of, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply]
  constructor <;> ring

/-- The symmetric part of the velocity gradient for simple planar shear.

Math Workspace anchor: h-2091c9b80e4a36ff
-/
noncomputable def simpleShearStrainRate (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, g / 2; g / 2, 0]

/-- The matrix inverse directly gives the dissipation, equal to the polymer
power input at the given steady shear.

Math Workspace anchor: h-2091c9b80e4a36ff
-/
theorem oldroyd_steady_shear_power_at_two (η : ℝ) {τ g : ℝ} (hτ : 0 < τ)
    (hs : τ * g = 2) :
    let A := oldroydSteadyShear (τ * g)
    let stress := oldroydPolymerStress η τ A
    let D := simpleShearStrainRate g
    A⁻¹ = !![(1 : ℝ) / 5, -2 / 5; -2 / 5, 9 / 5] ∧
    trace (A + A⁻¹ - (2 : ℝ) • 1) = 8 ∧
    η / (2 * τ ^ 2) * trace (A + A⁻¹ - (2 : ℝ) • 1) = 4 * η / τ ^ 2 ∧
    trace (stressᵀ * D) = 4 * η / τ ^ 2 := by
  have hA := (oldroyd_steady_shear_at_two η τ g hs).1
  have hInv : (oldroydSteadyShear (τ * g))⁻¹ = !![(1 : ℝ) / 5, -2 / 5; -2 / 5, 9 / 5] := by
    rw [hA]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hTrace : trace (oldroydSteadyShear (τ * g) + (oldroydSteadyShear (τ * g))⁻¹ -
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 8 := by
    rw [hInv, hA]
    norm_num [Matrix.trace_fin_two, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply]
  refine ⟨hInv, hTrace, ?_, ?_⟩
  · rw [hTrace]
    field_simp [hτ.ne']
    ring
  · have hg : g = 2 / τ :=
      (eq_div_iff hτ.ne').2 (by simpa only [mul_comm] using hs)
    change trace ((oldroydPolymerStress η τ (oldroydSteadyShear (τ * g)))ᵀ *
      simpleShearStrainRate g) = 4 * η / τ ^ 2
    rw [hA, hg]
    norm_num [oldroydPolymerStress, simpleShearStrainRate, Matrix.trace_fin_two,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply]
    field_simp [hτ.ne']
    ring

end MathLibrary.MathematicalRheology
