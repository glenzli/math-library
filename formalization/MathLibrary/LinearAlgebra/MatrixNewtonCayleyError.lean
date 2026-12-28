import MathLibrary.LinearAlgebra.RightHalfPlaneMatrixNewton
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator ENNReal NNReal Ring Topology

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- A strict spectral-radius bound yields one constant controlling all matrix powers.
Math Workspace anchor: h-3f53f14443fe7528 -/
theorem spectral_radius_strict_geometric_norm_bound (a : R) (q : ℝ)
    (hSpec : spectralRadius ℂ a < ENNReal.ofReal q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖a ^ n‖ ≤ C * q ^ n := by
  have hq : 0 < q := by
    by_contra! h
    rw [ENNReal.ofReal_of_nonpos h] at hSpec
    exact not_lt_zero hSpec
  have hRoot := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually
    (gt_mem_nhds hSpec)
  have hLarge : ∀ᶠ n : ℕ in atTop, ‖a ^ n‖ ≤ q ^ n := by
    filter_upwards [hRoot, eventually_ge_atTop (1 : ℕ)] with n hn hnpos
    have hnpos' : 0 < (n : ℝ) := by exact_mod_cast hnpos
    have hr : ‖a ^ n‖ ^ (1 / (n : ℝ)) < q := (ENNReal.ofReal_lt_ofReal_iff hq).mp hn
    have hPow := Real.rpow_lt_rpow (by positivity : 0 ≤ ‖a ^ n‖ ^ (1 / (n : ℝ))) hr hnpos'
    rw [← Real.rpow_mul (norm_nonneg _),one_div_mul_cancel hnpos'.ne',Real.rpow_one,
      Real.rpow_natCast] at hPow
    exact hPow.le
  obtain ⟨N,hN⟩ := eventually_atTop.1 hLarge
  let C : ℝ := 1 + ∑ n ∈ Finset.range N, ‖a ^ n‖ / q ^ n
  have hC : 1 ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun n _ => div_nonneg (norm_nonneg _) (by positivity))
  refine ⟨C,lt_of_lt_of_le zero_lt_one hC,fun n => ?_⟩
  by_cases h : n < N
  · have hSmall : ‖a ^ n‖ / q ^ n ≤ ∑ m ∈ Finset.range N, ‖a ^ m‖ / q ^ m :=
      Finset.single_le_sum (fun m _ => div_nonneg (norm_nonneg _) (by positivity))
        (Finset.mem_range.2 h)
    have hTotal : ‖a ^ n‖ / q ^ n ≤ C := by dsimp [C]; linarith
    exact (div_le_iff₀ (pow_pos hq n)).mp hTotal
  · calc
      ‖a ^ n‖ ≤ q ^ n := hN n (Nat.le_of_not_gt h)
      _ ≤ C * q ^ n := le_mul_of_one_le_left (by positivity) hC

omit [CompleteSpace R] in
/-- The exact error in the inverse Cayley transform at the identity.
Math Workspace anchor: h-9bb79962970f4320 -/
theorem inverse_cayley_sub_identity (D : R) (hD : IsUnit (1 - D)) :
    (1 + D) * (1 - D)⁻¹ʳ - 1 = (2 : ℂ) • (D * (1 - D)⁻¹ʳ) := by
  let U := (1 - D)⁻¹ʳ
  have hU : (1 - D) * U = 1 := Ring.mul_inverse_cancel _ hD
  have hTwo : (1 + D) - (1 - D) = (2 : ℂ) • D := by rw [two_smul]; abel
  change (1 + D) * U - 1 = (2 : ℂ) • (D * U)
  calc
    (1 + D) * U - 1 = ((1 + D) - (1 - D)) * U := by rw [sub_mul,hU]
    _ = (2 : ℂ) • (D * U) := by rw [hTwo,smul_mul_assoc]

/-- The Neumann norm bound for the inverse-Cayley error, valid when the norm of the unit is at
most one.
Math Workspace anchor: h-9bb79962970f4320 -/
theorem inverse_cayley_norm_error (D : R) (hOne : ‖(1 : R)‖ ≤ 1) (hD : ‖D‖ < 1) :
    ‖(1 + D) * (1 - D)⁻¹ʳ - 1‖ ≤ 2 * ‖D‖ / (1 - ‖D‖) := by
  have hInv : ‖(1 - D)⁻¹ʳ‖ ≤ (1 - ‖D‖)⁻¹ := by
    rw [← geom_series_eq_inverse D hD]
    exact (tsum_geometric_le_of_norm_lt_one D hD).trans (by linarith)
  rw [inverse_cayley_sub_identity D (isUnit_one_sub_of_norm_lt_one hD),norm_smul]
  have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hTwo, div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left hInv (norm_nonneg _))) (by norm_num)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact inverse-Cayley error identity and its norm estimate for the actual Newton iterates.
Math Workspace anchor: h-9bb79962970f4320 -/
theorem right_half_plane_newton_cayley_error (B : Matrix ι ι ℂ)
    (hB : spectrum ℂ B ⊆ {z | 0 < z.re}) (j : ℕ) :
    let R := (B - 1) * (B + 1)⁻¹
    let D := R ^ (2 ^ j)
    matrix_sign_newton_iterate B j - 1 = (2 : ℂ) • (D * (1 - D)⁻¹) ∧
    (‖D‖ < 1 → ‖matrix_sign_newton_iterate B j - 1‖ ≤ 2 * ‖D‖ / (1 - ‖D‖)) := by
  intro R D
  obtain ⟨hUnit, hFormula⟩ := (matrix_newton_right_half_plane B hB).1 j
  change matrix_sign_newton_iterate B j = (1 + D) * (1 - D)⁻¹ at hFormula
  have hInvUnit : IsUnit ((1 - D)⁻¹) := by
    have hProd : IsUnit ((1 + D) * (1 - D)⁻¹) := hFormula ▸ hUnit
    have hDet := (Matrix.isUnit_iff_isUnit_det _).mp hProd
    rw [Matrix.det_mul] at hDet
    exact (Matrix.isUnit_iff_isUnit_det _).mpr ((Commute.all _ _).isUnit_mul_iff.mp hDet).2
  have hD : IsUnit (1 - D) := Matrix.isUnit_nonsing_inv_iff.mp hInvUnit
  have hOne : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one,Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr (fun i => by simp)
  rw [hFormula, Matrix.nonsing_inv_eq_ringInverse]
  exact ⟨inverse_cayley_sub_identity D hD,inverse_cayley_norm_error D hOne⟩

end MathLibrary.LinearAlgebra
