import MathLibrary.LinearAlgebra.MatrixPerspectiveJointConvexity

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

local instance congruenceRealNormedSpace (n : Type*) [Fintype n] [DecidableEq n] :
    NormedSpace ℝ (Matrix n n ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix n n ℂ)

local instance congruenceCStarAlgebra (n : Type*) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

/-- Invertible congruence preserves the normalized real spectrum and acts on the actual
Hermitian matrix perspective by the same congruence.
Math Workspace anchor: h-add5ed5acb6ba27d -/
theorem matrix_perspective_invertible_congruence {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → ℝ) {A B S : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.PosDef) (hS : IsUnit S) :
    let A' := Sᴴ * A * S
    let B' := Sᴴ * B * S
    A'.IsHermitian ∧ B'.PosDef ∧
      spectrum ℝ (matrixPerspectiveNormalized A' B') = spectrum ℝ (matrixPerspectiveNormalized A B) ∧
      matrixPerspectiveCfc f A' B' = Sᴴ * matrixPerspectiveCfc f A B * S := by
  intro A' B'
  have hA' : A'.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul S hA
  have hB' : B'.PosDef := hS.posDef_star_left_conjugate_iff.mpr hB
  let R := CFC.sqrt B
  let P := CFC.sqrt B'
  let Q := R * S * P⁻¹
  let C := matrixPerspectiveNormalized A B
  let C' := matrixPerspectiveNormalized A' B'
  have hR : R.PosDef := hB.isStrictlyPositive.sqrt.posDef
  have hP : P.PosDef := hB'.isStrictlyPositive.sqrt.posDef
  have hRH : Rᴴ = R := hR.isHermitian.eq
  have hPH : Pᴴ = P := hP.isHermitian.eq
  have hPInvH : (P⁻¹)ᴴ = P⁻¹ := hP.inv.isHermitian.eq
  have hRInvH : (R⁻¹)ᴴ = R⁻¹ := hR.inv.isHermitian.eq
  have hRUnit := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hPUnit := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hRSquare : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hPSquare : P * P = B' := CFC.sqrt_mul_sqrt_self B' hB'.posSemidef.nonneg
  have hQAdj : Qᴴ = P⁻¹ * Sᴴ * R := by
    change (R * S * P⁻¹)ᴴ = P⁻¹ * Sᴴ * R
    simp only [Matrix.conjTranspose_mul, hPInvH, hRH, Matrix.mul_assoc]
  have hUnitary : Qᴴ * Q = 1 := by
    rw [hQAdj]
    calc
      _ = P⁻¹ * (Sᴴ * (R * R) * S) * P⁻¹ := by simp only [Q, Matrix.mul_assoc]
      _ = P⁻¹ * B' * P⁻¹ := by rw [hRSquare]
      _ = (P⁻¹ * P) * (P * P⁻¹) := by rw [← hPSquare]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul P hPUnit, Matrix.mul_nonsing_inv P hPUnit, Matrix.mul_one]
  let U : unitary (Matrix n n ℂ) := ⟨Q, Matrix.mem_unitaryGroup_iff'.mpr hUnitary⟩
  have hNormalize : C' = Qᴴ * C * Q := by
    rw [hQAdj]
    change P⁻¹ * (Sᴴ * A * S) * P⁻¹ = (P⁻¹ * Sᴴ * R) * (R⁻¹ * A * R⁻¹) * (R * S * P⁻¹)
    symm
    calc
      _ = P⁻¹ * Sᴴ * (R * R⁻¹) * A * (R⁻¹ * R) * S * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.mul_nonsing_inv R hRUnit, Matrix.nonsing_inv_mul R hRUnit]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hSpec : spectrum ℝ C' = spectrum ℝ C := by
    rw [hNormalize]
    exact Unitary.spectrum_star_left_conjugate (U := U)
  have hC : C.IsHermitian := by
    change (R⁻¹ * A * R⁻¹).IsHermitian
    simpa only [hRInvH] using Matrix.isHermitian_conjTranspose_mul_mul R⁻¹ hA
  have hF : ContinuousOn f (spectrum ℝ C) := by
    rw [hC.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  let φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star U)
  have hΦ (M : Matrix n n ℂ) : φ M = Qᴴ * M * Q := by
    simp only [φ, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, U]
  have hΦCont : Continuous φ := by
    change Continuous (fun M : Matrix n n ℂ => φ M)
    simp only [hΦ]
    fun_prop
  have hΦC : φ C = C' := (hΦ C).trans hNormalize.symm
  have hCfc : cfc f C' = Qᴴ * cfc f C * Q := by
    have hMap := StarAlgHomClass.map_cfc φ f C hF hΦCont hC.isSelfAdjoint (hC.isSelfAdjoint.map φ)
    simpa only [hΦC, hΦ] using hMap.symm
  have hQP : Q * P = R * S := by simp only [Q, Matrix.mul_assoc, Matrix.nonsing_inv_mul P hPUnit, Matrix.mul_one]
  have hPQ : P * Qᴴ = Sᴴ * R := by
    simpa only [Matrix.conjTranspose_mul, hPH, hRH] using congrArg Matrix.conjTranspose hQP
  refine ⟨hA', hB', hSpec, ?_⟩
  change P * cfc f C' * P = Sᴴ * (R * cfc f C * R) * S
  rw [hCfc]
  calc
    _ = (P * Qᴴ) * cfc f C * (Q * P) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hPQ, hQP]; simp only [Matrix.mul_assoc]

end

end MathLibrary.LinearAlgebra
