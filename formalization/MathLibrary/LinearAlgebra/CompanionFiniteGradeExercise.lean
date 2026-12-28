import MathLibrary.LinearAlgebra.MatrixPolynomialInfinityGrade

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped BigOperators Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} {d : ℕ}

/-- Math Workspace anchor: h-655a72d305eecb7e
At every actual finite parameter, appending zero leaves the matrix value unchanged. -/
theorem zeroPadCompanion_finite_value (A : Fin (d + 2) → Matrix ι ι R) (z : R) :
    companionMatrixPolynomialValue (zeroPadCompanionCoefficients A) z =
      companionMatrixPolynomialValue A z := by
  simp only [companionMatrixPolynomialValue]
  rw [Fin.sum_univ_castSucc]
  simp [zeroPadCompanionCoefficients]

/-- Math Workspace anchor: h-655a72d305eecb7e
The two actual companion pencil kernels are linearly equivalent via the common evaluated
matrix polynomial kernel. -/
def zeroPadCompanion_finiteKernelEquiv [Fintype ι] (A : Fin (d + 2) → Matrix ι ι R) (z : R) :
    LinearMap.ker (companionPencilAction A z) ≃ₗ[R]
      LinearMap.ker (companionPencilAction (zeroPadCompanionCoefficients A) z) :=
  ((companionPencilKernelEquiv A z).trans (LinearEquiv.ofEq _ _ (by
    rw [zeroPadCompanion_finite_value]))).trans (companionPencilKernelEquiv (zeroPadCompanionCoefficients A) z).symm

/-- Math Workspace anchor: h-655a72d305eecb7e
The new finite lift retains every old block and appends the next power of the parameter
times the original vector in the first block. -/
theorem zeroPadCompanion_finiteKernelEquiv_blocks [Fintype ι]
    (A : Fin (d + 2) → Matrix ι ι R) (z : R)
    (u : LinearMap.ker (companionPencilAction A z)) :
    (∀ j : Fin (d + 1), (zeroPadCompanion_finiteKernelEquiv A z u).val j.castSucc = u.val j) ∧
      (zeroPadCompanion_finiteKernelEquiv A z u).val (Fin.last (d + 1)) = z ^ (d + 1) • u.val 0 := by
  constructor
  · intro j
    simp only [zeroPadCompanion_finiteKernelEquiv, LinearEquiv.trans_apply,
      companionPencilKernelEquiv_symm_apply, LinearEquiv.coe_ofEq_apply,
      companionPencilKernelEquiv_apply, Fin.val_castSucc]
    exact ((companion_pencil_kernel_iff A z u.val).mp u.property).1 j |>.symm
  · simp only [zeroPadCompanion_finiteKernelEquiv, LinearEquiv.trans_apply,
      companionPencilKernelEquiv_symm_apply, LinearEquiv.coe_ofEq_apply,
      companionPencilKernelEquiv_apply, Fin.val_last]

/-- Math Workspace anchor: h-d5bf16acea636a52
The actual finite determinant polynomials, and hence all their root multiplicities, agree. -/
theorem zeroPadCompanion_finitePencil_algebraicMultiplicity [Fintype ι] [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) :
    let oldDet := (companionPencilMatrix (companionPolynomialCoefficients A) X).det
    let newDet := (companionPencilMatrix
      (companionPolynomialCoefficients (zeroPadCompanionCoefficients A)) X).det
    newDet = oldDet ∧ ∀ z : R, newDet.rootMultiplicity z = oldDet.rootMultiplicity z := by
  dsimp only
  have h := zeroPadCompanion_finite_determinant A
  rw [← companionPencil_equal_determinant_polynomials, ← companionPencil_equal_determinant_polynomials] at h
  exact ⟨h, fun z => congrArg (Polynomial.rootMultiplicity z) h⟩

/-- Math Workspace anchor: h-d5bf16acea636a52
The sizes of the actual row spaces differ by exactly one coefficient block. -/
theorem zeroPadCompanion_finitePencil_size [Fintype ι] :
    Fintype.card (Fin ((d + 1) + 1) × ι) = Fintype.card (Fin (d + 1) × ι) + Fintype.card ι := by
  simp [Nat.add_mul]

/-- Math Workspace anchor: h-d5bf16acea636a52
The geometric multiplicities of the actual pencils agree at every finite parameter. -/
theorem zeroPadCompanion_finitePencil_geometricMultiplicity {K : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (A : Fin (d + 2) → Matrix ι ι K) (z : K) :
    Module.finrank K (LinearMap.ker (companionPencilMatrix (zeroPadCompanionCoefficients A) z).mulVecLin) =
      Module.finrank K (LinearMap.ker (companionPencilMatrix A z).mulVecLin) := by
  rw [companionPencil_geometricMultiplicity_eq, companionPencil_geometricMultiplicity_eq,
    zeroPadCompanion_finite_value]

end MathLibrary.LinearAlgebra
