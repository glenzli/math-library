import MathLibrary.MathematicalControl.QuadraticPassivity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The exact scalar passive storage and output dissipation
-/

namespace MathLibrary.MathematicalControl

open Matrix

private theorem scalar_storage_posDef (p : ℝ) (hp : 0 < p) : (!![p] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  have hdiag : (!![p] : Matrix (Fin 1) (Fin 1) ℝ) = diagonal ![p] := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [hdiag, posDef_diagonal_iff]
  intro i
  fin_cases i
  exact hp

/-- For the actual scalar model, the feasible storage coefficient is two and the full range is 0 ≤ α ≤ 1/9.
Math Workspace anchor: h-ec30789b8457fff3. -/
theorem scalar_passivity_certificate_iff (p α : ℝ) :
    (0 < p ∧ 0 ≤ α ∧ QuadraticPassivityInequality !![-2] !![p] !![3] !![6] α) ↔
      p = 2 ∧ 0 ≤ α ∧ α ≤ 1 / 9 := by
  constructor
  · rintro ⟨hp, hα, hpass⟩
    have h := (quadratic_passivity_iff !![-2] !![p] (scalar_storage_posDef p hp) !![3] !![6] α).1 hpass
    have hb := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) h.1
    norm_num [Matrix.mul_apply, Fin.sum_univ_one] at hb
    have hp' : p = 2 := by linarith
    subst p
    have hq := h.2.dotProduct_mulVec_nonneg (![1] : Fin 1 → ℝ)
    norm_num [quadraticPassiveDissipation, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one] at hq
    exact ⟨rfl, hα, by linarith⟩
  · rintro ⟨rfl, hα, hmax⟩
    refine ⟨by norm_num, hα, ?_⟩
    intro x u
    norm_num [quadraticPassiveRate, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.add_apply]
    have hcoeff : 0 ≤ 4 - 36 * α := by linarith
    nlinarith only [mul_nonneg hcoeff (sq_nonneg (x 0))]

/-- Along the given scalar differential equation, the storage derivative equals −4x² + 6ux.
Math Workspace anchor: h-ec30789b8457fff3. -/
theorem scalar_passivity_storage_hasDerivAt (x u : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (-2 * x t + 3 * u t) t) :
    HasDerivAt (fun s => (2 : ℝ) * x s ^ 2 / 2) (-4 * x t ^ 2 + 6 * u t * x t) t := by
  convert ((hx.pow 2).const_mul (2 : ℝ)).div_const 2 using 1
  norm_num
  ring

/-- The supply inequality is an equality at the maximum dissipation coefficient, at every state and input.
Math Workspace anchor: h-ec30789b8457fff3. -/
theorem scalar_passivity_maximal_dissipation_eq (x u : ℝ) :
    -4 * x ^ 2 + 6 * u * x = u * (6 * x) - (1 / 9 : ℝ) * (6 * x) ^ 2 := by
  ring

end MathLibrary.MathematicalControl
