import MathLibrary.LinearAlgebra.MatrixSquareRootNewton
import MathLibrary.LinearAlgebra.PrincipalSquareRootExistenceUniqueness
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Matrix Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ

/-- For a square-zero perturbation of the identity, the first actual Newton square-root
iterate is the unique right-half-plane root and every subsequent iterate equals it.
Math Workspace anchor: h-6496fee4a21fb2ca -/
theorem exercise_196_2_nilpotent_newton (N : M) (hN : N ^ 2 = 0) :
    let A := 1 + N
    let S := 1 + (2 : ℂ)⁻¹ • N
    matrix_square_root_newton_iterate A 0 = 1 ∧
      matrix_square_root_newton_iterate A 1 = S ∧ S ^ 2 = A ∧
      (∀ z ∈ spectrum ℂ S, z = 1) ∧
      (∀ T : M, T ^ 2 = A → (∀ z ∈ spectrum ℂ T, 0 < z.re) → T = S) ∧
      ∀ j, matrix_square_root_newton_iterate A (j + 1) = S := by
  intro A S
  let H : M := (2 : ℂ)⁻¹ • N
  have hTwo : (2 : ℂ) ≠ 0 := by norm_num
  have hHalf (T : M) : (2 : ℂ)⁻¹ • (T + T) = T := by
    rw [← two_smul ℂ T, smul_smul, inv_mul_cancel₀ hTwo, one_smul]
  have hHN : H + H = N := by
    change (2 : ℂ)⁻¹ • N + (2 : ℂ)⁻¹ • N = N
    rw [← smul_add, hHalf]
  have hH : H ^ 2 = 0 := by
    have hNN : N * N = 0 := by simpa only [pow_two] using hN
    change ((2 : ℂ)⁻¹ • N) ^ 2 = 0
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, hNN, smul_zero, smul_zero]
  have hSquare : S ^ 2 = A := by
    change (1 + H) ^ 2 = 1 + N
    calc
      _ = 1 + (H + H) + H ^ 2 := by noncomm_ring
      _ = 1 + N := by rw [hHN, hH, add_zero]
  have hShiftedSpectrum (T : M) (hT : T ^ 2 = 0) (z : ℂ)
      (hz : z ∈ spectrum ℂ (1 + T)) : z = 1 := by
    have hzT : z - 1 ∈ spectrum ℂ T := by
      have hs : z - 1 + 1 ∈ spectrum ℂ (1 + T) := by rwa [sub_add_cancel]
      rw [spectrum.add_mem_iff] at hs
      simpa only [map_one, ← add_assoc, neg_add_cancel, zero_add] using hs
    have hz0 : (z - 1) ^ 2 ∈ spectrum ℂ (0 : M) := hT ▸ spectrum.pow_mem_pow T 2 hzT
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 2)
    by_contra hne
    have hun := (isUnit_iff_ne_zero.mpr hne).map (algebraMap ℂ M)
    exact spectrum.mem_iff.mp hz0 (by simpa only [sub_zero] using hun)
  have hSSpec (z : ℂ) (hz : z ∈ spectrum ℂ S) : z = 1 := hShiftedSpectrum H hH z hz
  have hSPos (z : ℂ) (hz : z ∈ spectrum ℂ S) : 0 < z.re := by
    rw [hSSpec z hz]
    norm_num
  have hAxis : Disjoint (spectrum ℂ A) {z : ℂ | z.im = 0 ∧ z.re ≤ 0} := by
    apply Set.disjoint_left.mpr
    intro z hz hbad
    have hz1 := hShiftedSpectrum N hN z hz
    have hn := hbad.2
    rw [hz1] at hn
    norm_num at hn
  obtain ⟨R, _, hUnique⟩ := principal_square_root_exists_unique A hAxis
  have hSUnit : IsUnit S := spectrum.isUnit_of_zero_notMem ℂ (fun hz => by
    have h := hSSpec 0 hz
    norm_num at h)
  have hFirst : matrix_square_root_newton_iterate A 1 = S := by
    change (2 : ℂ)⁻¹ • ((1 : M) + (1 : M)⁻¹ * A) = S
    have hInvOne : (1 : M)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one (1 : M))
    rw [hInvOne, one_mul]
    change (2 : ℂ)⁻¹ • ((1 : M) + (1 + N)) = 1 + (2 : ℂ)⁻¹ • N
    rw [← add_assoc, smul_add, hHalf]
  have hLater (j : ℕ) : matrix_square_root_newton_iterate A (j + 1) = S := by
    induction j with
    | zero => exact hFirst
    | succ j ih =>
      rw [matrix_square_root_newton_iterate, ih, ← hSquare, pow_two,
        Matrix.nonsing_inv_mul_cancel_left S S ((Matrix.isUnit_iff_isUnit_det S).mp hSUnit), hHalf]
  exact ⟨rfl, hFirst, hSquare, hSSpec, fun T hT hTPos =>
    (hUnique T ⟨hT, hTPos⟩).trans (hUnique S ⟨hSquare, hSPos⟩).symm, hLater⟩

end MathLibrary.LinearAlgebra
