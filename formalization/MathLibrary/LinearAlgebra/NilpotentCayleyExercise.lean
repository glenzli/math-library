import MathLibrary.LinearAlgebra.RightHalfPlaneMatrixNewton
import MathLibrary.LinearAlgebra.MatrixSignSpectralProjection
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Tactic.NoncommRing

namespace MathLibrary.LinearAlgebra

open Filter Matrix
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ

/-- For a square-zero perturbation of the identity, the exact inverses and Cayley transform
are linear in the perturbation, and the actual Newton sign sequence reaches the identity
at its first step and stays there.
Math Workspace anchor: h-c28ffaf5940f842b -/
theorem exercise_194_3_nilpotent_cayley (N : M) (hN : N ^ 2 = 0) :
    let B := 1 + N
    let R := (B - 1) * (B + 1)⁻¹
    B⁻¹ = 1 - N ∧ (B + 1)⁻¹ = (2 : ℂ)⁻¹ • (1 : M) - (4 : ℂ)⁻¹ • N ∧
      R = (2 : ℂ)⁻¹ • N ∧ R ^ 2 = 0 ∧
      matrix_sign_newton_iterate B 1 = (1 + R ^ 2) * (1 - R ^ 2)⁻¹ ∧
      (∀ j, IsUnit (matrix_sign_newton_iterate B j)) ∧
      (∀ j, matrix_sign_newton_iterate B (j + 1) = 1) ∧
      Tendsto (matrix_sign_newton_iterate B) atTop (𝓝 1) ∧
      ∃ hB : ∀ z, Module.End.HasEigenvalue B.mulVecLin z → z.re ≠ 0, matrix_sign B hB = 1 := by
  intro B R
  let H := (2 : ℂ)⁻¹ • N
  have hNN : N * N = 0 := by simpa only [pow_two] using hN
  have hTwo : (2 : ℂ) ≠ 0 := by norm_num
  have hHalf : (2 : ℂ)⁻¹ • ((1 : M) + 1) = 1 := by
    rw [← two_smul ℂ (1 : M), smul_smul, inv_mul_cancel₀ hTwo, one_smul]
  have hInv : B⁻¹ = 1 - N := by
    apply Matrix.inv_eq_right_inv
    change (1 + N) * (1 - N) = 1
    calc
      _ = 1 - N * N := by noncomm_ring
      _ = 1 := by rw [hNN, sub_zero]
  have hHH : H * H = 0 := by
    simp only [H, Matrix.smul_mul, Matrix.mul_smul, hNN, smul_zero]
  have hBP : B + 1 = (2 : ℂ) • (1 + H) := by
    simp only [B, H, smul_add, smul_smul, mul_inv_cancel₀ hTwo, one_smul, two_smul]
    abel
  have hPInv : (B + 1)⁻¹ = (2 : ℂ)⁻¹ • (1 - H) := by
    apply Matrix.inv_eq_right_inv
    rw [hBP, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hTwo, one_smul]
    calc
      _ = 1 - H * H := by noncomm_ring
      _ = 1 := by rw [hHH, sub_zero]
  have hPInvExact : (B + 1)⁻¹ = (2 : ℂ)⁻¹ • (1 : M) - (4 : ℂ)⁻¹ • N := by
    have hQuarter : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
    rw [hPInv, smul_sub]
    simp only [H, smul_smul, hQuarter]
  have hR : R = H := by
    have hMinus : B - 1 = N := by dsimp [B]; abel
    have hNH : N * H = 0 := by simp only [H, Matrix.mul_smul, hNN, smul_zero]
    change (B - 1) * (B + 1)⁻¹ = H
    rw [hMinus, hPInv, Matrix.mul_smul, mul_sub, mul_one, hNH, sub_zero]
  have hRSq : R ^ 2 = 0 := by rw [hR, pow_two, hHH]
  have hSpec (z : ℂ) (hz : z ∈ spectrum ℂ B) : z = 1 := by
    have hs : z - 1 + 1 ∈ spectrum ℂ B := by simpa only [sub_add_cancel] using hz
    rw [spectrum.add_mem_iff] at hs
    have hn : z - 1 ∈ spectrum ℂ N := by
      simpa only [B, map_one, ← add_assoc, neg_add_cancel, zero_add] using hs
    have hp : (z - 1) ^ 2 ∈ spectrum ℂ (0 : M) := hN ▸ spectrum.pow_mem_pow N 2 hn
    have hzPow : (z - 1) ^ 2 = 0 := by
      by_contra h
      have hunit := (isUnit_iff_ne_zero.mpr h).map (algebraMap ℂ M)
      exact (spectrum.mem_iff.mp hp) (by simpa only [sub_zero] using hunit)
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzPow)
  have hRight : spectrum ℂ B ⊆ {z | 0 < z.re} := by
    intro z hz
    simp [hSpec z hz]
  obtain ⟨hAll, hLimit⟩ := matrix_newton_right_half_plane B hRight
  have hFormula : matrix_sign_newton_iterate B 1 = (1 + R ^ 2) * (1 - R ^ 2)⁻¹ := by
    simpa only [R, pow_one] using (hAll 1).2
  have hFixed (j : ℕ) : matrix_sign_newton_iterate B (j + 1) = 1 := by
    induction j with
    | zero => simp [hFormula, hRSq]
    | succ j ih =>
      have hInvOne : (1 : M)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one (1 : M))
      rw [matrix_sign_newton_iterate, ih, hInvOne, hHalf]
  have hEigenPos (z : ℂ) (hz : Module.End.HasEigenvalue B.mulVecLin z) : 0 < z.re := by
    apply hRight
    apply Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly B.mulVecLin z).mp hz
    change (B.toLin').charpoly.IsRoot z at hr
    simpa only [Matrix.charpoly_toLin'] using hr
  have hB (z : ℂ) (hz : Module.End.HasEigenvalue B.mulVecLin z) : z.re ≠ 0 :=
    ne_of_gt (hEigenPos z hz)
  have hNegative : matrix_sign_negative_space B = ⊥ := by
    apply le_antisymm ?_ bot_le
    refine iSup_le fun z => iSup_le fun hz => ?_
    have hZero : Module.End.maxGenEigenspace B.mulVecLin z = ⊥ := by
      by_contra hf
      have he : Module.End.HasEigenvalue B.mulVecLin z := by
        apply Module.End.hasEigenvalue_of_hasGenEigenvalue (k := Module.finrank ℂ (ι → ℂ))
        change Module.End.genEigenspace B.mulVecLin z (Module.finrank ℂ (ι → ℂ)) ≠ ⊥
        rwa [← Module.End.maxGenEigenspace_eq_genEigenspace_finrank]
      exact lt_asymm hz (hEigenPos z he)
    exact hZero.le
  have hSign : (1 : Module.End ℂ (ι → ℂ)) = matrix_sign_operator B hB := by
    apply matrix_sign_operator_unique B hB
    · intro x _
      rfl
    · intro x hx
      rw [hNegative, Submodule.mem_bot] at hx
      simp [hx]
  refine ⟨hInv, hPInvExact, hR, hRSq, hFormula, fun j => (hAll j).1, hFixed, hLimit, hB, ?_⟩
  unfold matrix_sign
  rw [← hSign, map_one]

end MathLibrary.LinearAlgebra
