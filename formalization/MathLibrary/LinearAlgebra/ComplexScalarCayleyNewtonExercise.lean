import MathLibrary.LinearAlgebra.RightHalfPlaneMatrixNewton
import Mathlib.Tactic.NormNum

/-!
# Scalar Newton sign iteration starting at one plus the imaginary unit

The unique entry of the actual one-by-one Newton iterate obeys the scalar
recurrence. The right-half-plane theorem supplies its inverse-Cayley formula
and its limit.
-/

namespace MathLibrary.LinearAlgebra

open Filter Matrix Set
open scoped Matrix.Norms.L2Operator Topology

/-- The scalar Cayley value, denominators, actual Newton iterates and limit in
Exercise 194.4. The positive limit differs from the normalized input.

Math Workspace anchor: h-f95b25face7b8446 -/
theorem exercise_194_4_scalar_cayley_newton :
    let z₀ : ℂ := 1 + Complex.I
    let R := (z₀ - 1) / (z₀ + 1)
    let B := algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) z₀
    let X := fun j => matrix_sign_newton_iterate B j 0 0
    z₀.re = 1 ∧ z₀ + 1 ≠ 0 ∧ R = (1 + 2 * Complex.I) / 5 ∧
      ‖R‖ = 1 / Real.sqrt 5 ∧ ‖R‖ < 1 ∧ X 0 = z₀ ∧
      (∀ j : ℕ, X (j + 1) = (X j + (X j)⁻¹) / 2) ∧
      (∀ j : ℕ, (1 - R ^ (2 ^ j)) ≠ 0 ∧ (1 + R ^ (2 ^ j)) ≠ 0 ∧
        X j ≠ 0 ∧ X j + 1 ≠ 0 ∧ X j + 1 = 2 / (1 - R ^ (2 ^ j)) ∧
        X j = (1 + R ^ (2 ^ j)) / (1 - R ^ (2 ^ j))) ∧
      Tendsto (fun j : ℕ => R ^ (2 ^ j)) atTop (𝓝 0) ∧
      Tendsto X atTop (𝓝 1) ∧ z₀ / (‖z₀‖ : ℂ) ≠ 1 := by
  intro z₀ R B X
  have hReal : z₀.re = 1 := by simp [z₀]
  have hInitialDen : z₀ + 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    norm_num [Complex.add_re, hReal] at h'
  have hCayley : R = (1 + 2 * Complex.I) / 5 := by
    change (z₀ - 1) / (z₀ + 1) = _
    apply (div_eq_iff hInitialDen).2
    apply Complex.ext <;>
      norm_num [z₀, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
        Complex.normSq_apply]
  have hNumNorm : ‖(1 + 2 * Complex.I : ℂ)‖ = Real.sqrt 5 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    norm_num [Complex.mul_re, Complex.mul_im]
  have hSqrtPositive : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hNorm : ‖R‖ = 1 / Real.sqrt 5 := by
    rw [hCayley, norm_div, hNumNorm]
    norm_num
    rw [← one_div]
    apply (div_eq_div_iff (by norm_num : (5 : ℝ) ≠ 0) hSqrtPositive.ne').2
    simpa only [one_mul] using Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hNormLt : ‖R‖ < 1 := by
    rw [hNorm, div_lt_one hSqrtPositive]
    exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).2 (by norm_num)
  let e : Matrix (Fin 1) (Fin 1) ℂ →ₐ[ℂ] ℂ :=
    { toFun := fun M => M 0 0
      map_one' := by simp
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := by
        intro M N
        simp [Matrix.mul_apply]
      commutes' := by
        intro a
        simp [Matrix.algebraMap_eq_diagonal] }
  let D := (B - 1) * (B + 1)⁻¹
  have hSpectrum : spectrum ℂ B ⊆ {z | 0 < z.re} := by
    change spectrum ℂ (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) z₀) ⊆ _
    rw [spectrum.scalar_eq]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    simpa only [Set.mem_setOf_eq, hReal] using (zero_lt_one : (0 : ℝ) < 1)
  have hGeneral := matrix_newton_right_half_plane B hSpectrum
  have hEvalInv (M : Matrix (Fin 1) (Fin 1) ℂ) : e (M⁻¹) = (e M)⁻¹ := by
    change (M⁻¹) 0 0 = (M 0 0)⁻¹
    simp only [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv]
  have hEvalB : e B = z₀ := e.commutes z₀
  have hEvalD : e D = R := by
    simp only [D, map_mul, map_sub, map_add, map_one, hEvalInv, hEvalB, R, div_eq_mul_inv]
  have hBase : X 0 = z₀ := by
    change e B = z₀
    exact hEvalB
  have hStep (j : ℕ) : X (j + 1) = (X j + (X j)⁻¹) / 2 := by
    change e (matrix_sign_newton_iterate B (j + 1)) =
      (e (matrix_sign_newton_iterate B j) + (e (matrix_sign_newton_iterate B j))⁻¹) / 2
    rw [matrix_sign_newton_iterate, map_smul, map_add, hEvalInv, smul_eq_mul,
      div_eq_mul_inv, mul_comm]
  have hFormula (j : ℕ) : X j = (1 + R ^ (2 ^ j)) / (1 - R ^ (2 ^ j)) := by
    have h := congrArg e (hGeneral.1 j).2
    change e (matrix_sign_newton_iterate B j) = e ((1 + D ^ (2 ^ j)) * (1 - D ^ (2 ^ j))⁻¹) at h
    simpa only [map_mul, map_add, map_sub, map_one, map_pow, hEvalInv, hEvalD, div_eq_mul_inv] using h
  have hPowBound (j : ℕ) : ‖R ^ (2 ^ j : ℕ)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hNormLt (pow_ne_zero _ (by decide))
  have hMinus (j : ℕ) : (1 - R ^ (2 ^ j)) ≠ 0 := by
    intro h
    have heq : R ^ (2 ^ j : ℕ) = 1 := (sub_eq_zero.mp h).symm
    have hlt := hPowBound j
    rw [heq, norm_one] at hlt
    exact (lt_irrefl _ hlt)
  have hPlus (j : ℕ) : (1 + R ^ (2 ^ j)) ≠ 0 := by
    intro h
    have heq : R ^ (2 ^ j : ℕ) = -1 := by
      calc
        _ = (1 + R ^ (2 ^ j : ℕ)) - 1 := by ring
        _ = -1 := by rw [h, zero_sub]
    have hlt := hPowBound j
    rw [heq, norm_neg, norm_one] at hlt
    exact (lt_irrefl _ hlt)
  have hNonzero (j : ℕ) : X j ≠ 0 := by
    change e (matrix_sign_newton_iterate B j) ≠ 0
    exact isUnit_iff_ne_zero.mp (((hGeneral.1 j).1).map e.toRingHom)
  have hShiftValue (j : ℕ) : X j + 1 = 2 / (1 - R ^ (2 ^ j)) := by
    rw [hFormula]
    symm
    apply (div_eq_iff (hMinus j)).2
    rw [add_mul, div_mul_cancel₀ _ (hMinus j), one_mul]
    ring
  have hShift (j : ℕ) : X j + 1 ≠ 0 := by
    rw [hShiftValue]
    exact div_ne_zero (by norm_num) (hMinus j)
  have hExp : Tendsto (fun j : ℕ => (2 : ℕ) ^ j) atTop atTop :=
    tendsto_atTop_mono (fun _ => (Nat.lt_pow_self (by decide : 1 < 2)).le) tendsto_id
  have hDecay : Tendsto (fun j : ℕ => R ^ (2 ^ j)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hNormLt).comp hExp
  have hEval : Continuous (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) :=
    (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))
  have hLimit : Tendsto X atTop (𝓝 1) := by
    simpa only [X, Matrix.one_apply_eq] using hEval.continuousAt.tendsto.comp hGeneral.2
  have hDirection : z₀ / (‖z₀‖ : ℂ) ≠ 1 := by
    have hZ : z₀ ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      norm_num [hReal] at h'
    have hN : (‖z₀‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hZ)
    intro h
    have h' := congrArg Complex.im ((div_eq_iff hN).1 h)
    simp [z₀] at h'
  exact ⟨hReal, hInitialDen, hCayley, hNorm, hNormLt, hBase, hStep,
    fun j => ⟨hMinus j, hPlus j, hNonzero j, hShift j, hShiftValue j, hFormula j⟩, hDecay, hLimit, hDirection⟩

end MathLibrary.LinearAlgebra
