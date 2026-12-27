import MathLibrary.LinearAlgebra.MatrixPerspectiveJointConvexity
import MathLibrary.LinearAlgebra.RectangularMatrixFractional
import MathLibrary.LinearAlgebra.OperatorJensenMixtures

namespace MathLibrary.LinearAlgebra

noncomputable section

open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

local instance specialPerspectiveRealNormedSpace (n : Type*) [Fintype n] [DecidableEq n] :
    NormedSpace ℝ (Matrix n n ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix n n ℂ)

local instance specialPerspectiveCStarAlgebra (n : Type*) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

private theorem hermitian_cfc_square {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : cfc (fun x : ℝ => x ^ 2) A = A ^ 2 := by
  simpa only [id_eq, cfc_id ℝ A hA.isSelfAdjoint] using
    cfc_pow (id : ℝ → ℝ) 2 A continuousOn_id hA.isSelfAdjoint

/-- The actual square perspective of a Hermitian numerator and a positive definite scale.
Math Workspace anchor: h-b91b0b2172bcc2a5 -/
theorem square_matrix_perspective_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.PosDef) :
    matrixPerspectiveCfc (fun x => x ^ 2) A B = A * B⁻¹ * A := by
  let R := CFC.sqrt B
  let C := matrixPerspectiveNormalized A B
  have hR : R.PosDef := hB.isStrictlyPositive.sqrt.posDef
  have hRA : (R⁻¹)ᴴ = R⁻¹ := hR.inv.isHermitian.eq
  have hC : C.IsHermitian := by
    change (R⁻¹ * A * R⁻¹).IsHermitian
    simpa only [hRA] using Matrix.isHermitian_conjTranspose_mul_mul R⁻¹ hA
  have hRUnit := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hSquare : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hInverse : R⁻¹ * R⁻¹ = B⁻¹ := by rw [← Matrix.mul_inv_rev, hSquare]
  change R * cfc (fun x : ℝ => x ^ 2) C * R = _
  rw [hermitian_cfc_square hC]
  change R * (R⁻¹ * A * R⁻¹) ^ 2 * R = _
  calc
    _ = (R * R⁻¹) * A * (R⁻¹ * R⁻¹) * A * (R⁻¹ * R) := by
      simp only [pow_two, Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.mul_nonsing_inv R hRUnit, Matrix.nonsing_inv_mul R hRUnit,
        hInverse, Matrix.one_mul, Matrix.mul_one]

/-- The actual inverse perspective of a positive definite numerator and scale.
Math Workspace anchor: h-b91b0b2172bcc2a5 -/
theorem inverse_matrix_perspective_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    matrixPerspectiveCfc (fun x => x⁻¹) A B = B * A⁻¹ * B := by
  let R := CFC.sqrt B
  let C := matrixPerspectiveNormalized A B
  have hR : R.PosDef := hB.isStrictlyPositive.sqrt.posDef
  have hRA : (R⁻¹)ᴴ = R⁻¹ := hR.inv.isHermitian.eq
  have hRInv : IsUnit R⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hR.isUnit
  have hC : C.PosDef := by
    change (R⁻¹ * A * R⁻¹).PosDef
    simpa only [Matrix.star_eq_conjTranspose, hRA] using
      hRInv.posDef_star_left_conjugate_iff.mpr hA
  have hCInv : cfc (fun x : ℝ => x⁻¹) C = C⁻¹ := by
    rw [cfc_ringInverse_id C hC.isUnit hC.isHermitian.isSelfAdjoint, ← Matrix.nonsing_inv_eq_ringInverse]
  have hRUnit := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hSquare : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  change R * cfc (fun x : ℝ => x⁻¹) C * R = _
  rw [hCInv]
  change R * (R⁻¹ * A * R⁻¹)⁻¹ * R = _
  calc
    _ = (R * R) * A⁻¹ * (R * R) := by
      simp only [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv R hRUnit, Matrix.mul_assoc]
    _ = _ := by rw [hSquare]

private theorem perspective_square_compression {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℂ} (hA : A.IsHermitian)
    {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) : (Vᴴ * A * V) ^ 2 ≤ Vᴴ * A ^ 2 * V := by
  let e := (Fintype.equivFin m).symm
  let e' := (Fintype.equivFin n).symm
  let D := A.submatrix e e
  let W := V.submatrix e e'
  have hD : D.IsHermitian := hA.submatrix e
  have hW : Wᴴ * W = 1 := by
    change (V.submatrix e e')ᴴ * V.submatrix e e' = 1
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hV, Matrix.submatrix_one_equiv]
  have hSingle : (∑ _ : Unit, Wᴴ * W) = 1 := by simpa using hW
  have hFin : (Wᴴ * D * W) ^ 2 ≤ Wᴴ * D ^ 2 * W := by
    simpa using square_heterogeneous_jensen (d := fun _ : Unit => Fintype.card m)
      (A := fun _ => D) (V := fun _ => W) (fun _ => hD) hSingle
  have hRenumbered : ((Vᴴ * A * V) ^ 2).submatrix e' e' ≤ (Vᴴ * A ^ 2 * V).submatrix e' e' := by
    simpa only [W, D, pow_two, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv] using hFin
  apply Matrix.le_iff.mpr
  apply (Matrix.posSemidef_submatrix_equiv e').mp
  simpa only [Matrix.submatrix_sub] using Matrix.le_iff.mp hRenumbered

/-- Joint convexity of the actual square perspective and its quadratic matrix formula.
Math Workspace anchor: h-b91b0b2172bcc2a5 -/
theorem square_matrix_perspective_joint_convex {n : Type} [Fintype n] [DecidableEq n]
    {A₁ A₂ B₁ B₂ : Matrix n n ℂ} (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let A := t • A₁ + (1 - t) • A₂
    let B := t • B₁ + (1 - t) • B₂
    A.IsHermitian ∧ B.PosDef ∧
      (matrixPerspectiveCfc (fun x => x ^ 2) A B ≤
        t • matrixPerspectiveCfc (fun x => x ^ 2) A₁ B₁ +
          (1 - t) • matrixPerspectiveCfc (fun x => x ^ 2) A₂ B₂) ∧
      A * B⁻¹ * A ≤ t • (A₁ * B₁⁻¹ * A₁) + (1 - t) • (A₂ * B₂⁻¹ * A₂) := by
  intro A B
  have hJ : MatrixCompressionConvexOn (fun x => x ^ 2) univ := by
    intro m k _ _ _ _ T V hT _ hV
    rw [hermitian_cfc_square (Matrix.isHermitian_conjTranspose_mul_mul V hT), hermitian_cfc_square hT]
    exact perspective_square_compression hT hV
  have h := matrix_perspective_joint_convexity (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (fun x => x ^ 2) hA₁ hA₂ hB₁ hB₂ (Set.subset_univ _) (Set.subset_univ _) ht₀ ht₁
  have hCfc := h.2.2.2.1 hJ
  change matrixPerspectiveCfc (fun x => x ^ 2) A B ≤
    t • matrixPerspectiveCfc (fun x => x ^ 2) A₁ B₁ + (1 - t) • matrixPerspectiveCfc (fun x => x ^ 2) A₂ B₂ at hCfc
  have hA : A.IsHermitian := h.1
  have hB : B.PosDef := h.2.1
  refine ⟨hA, hB, hCfc, ?_⟩
  rwa [square_matrix_perspective_eq hA hB,
    square_matrix_perspective_eq hA₁ hB₁, square_matrix_perspective_eq hA₂ hB₂] at hCfc

/-- Joint convexity of the actual inverse perspective and its inverse quadratic matrix formula.
Math Workspace anchor: h-b91b0b2172bcc2a5 -/
theorem inverse_matrix_perspective_joint_convex {n : Type} [Fintype n] [DecidableEq n]
    {A₁ A₂ B₁ B₂ : Matrix n n ℂ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let A := t • A₁ + (1 - t) • A₂
    let B := t • B₁ + (1 - t) • B₂
    A.PosDef ∧ B.PosDef ∧
      (matrixPerspectiveCfc (fun x => x⁻¹) A B ≤
        t • matrixPerspectiveCfc (fun x => x⁻¹) A₁ B₁ +
          (1 - t) • matrixPerspectiveCfc (fun x => x⁻¹) A₂ B₂) ∧
      B * A⁻¹ * B ≤ t • (B₁ * A₁⁻¹ * B₁) + (1 - t) • (B₂ * A₂⁻¹ * B₂) := by
  intro A B
  have h := rectangular_matrix_fractional_joint_convex B₁ B₂ hA₁ hA₂ ht₀ ht₁
  have hB : B.PosDef := (rectangular_matrix_fractional_joint_convex A₁ A₂ hB₁ hB₂ ht₀ ht₁).1
  have hFormula : B * A⁻¹ * B ≤ t • (B₁ * A₁⁻¹ * B₁) + (1 - t) • (B₂ * A₂⁻¹ * B₂) := by
    have hBound := h.2
    change B * A⁻¹ * Bᴴ ≤ t • (B₁ * A₁⁻¹ * B₁ᴴ) + (1 - t) • (B₂ * A₂⁻¹ * B₂ᴴ) at hBound
    simpa only [hB.isHermitian.eq, hB₁.isHermitian.eq, hB₂.isHermitian.eq] using hBound
  refine ⟨h.1, hB, ?_, hFormula⟩
  rw [inverse_matrix_perspective_eq h.1 hB,
    inverse_matrix_perspective_eq hA₁ hB₁, inverse_matrix_perspective_eq hA₂ hB₂]
  exact hFormula

end

end MathLibrary.LinearAlgebra
