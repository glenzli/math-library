import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Submodule

variable {ι : Type*} [Fintype ι]

/-- The sum of the actual generalized eigenspaces in the open right half-plane.
Math Workspace anchor: h-63dfb6a170d6b8b3 -/
noncomputable def matrix_sign_positive_space (A : Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) :=
  ⨆ (z : ℂ) (_ : 0 < z.re), Module.End.maxGenEigenspace A.mulVecLin z

/-- The sum of the actual generalized eigenspaces in the open left half-plane.
Math Workspace anchor: h-63dfb6a170d6b8b3 -/
noncomputable def matrix_sign_negative_space (A : Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) :=
  ⨆ (z : ℂ) (_ : z.re < 0), Module.End.maxGenEigenspace A.mulVecLin z

/-- In the coordinate space, the maximal generalized eigenspace uses the power given by
matrix size.
Math Workspace anchor: h-63dfb6a170d6b8b3 -/
theorem matrix_sign_maxGenEigenspace_eq_ker (A : Matrix ι ι ℂ) (z : ℂ) :
    Module.End.maxGenEigenspace A.mulVecLin z =
      LinearMap.ker ((A.mulVecLin - z • 1) ^ Fintype.card ι) := by
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.finrank_pi,
    Module.End.genEigenspace_nat]

/-- The spectral half-plane spaces are complementary if the actual matrix has no eigenvalue
on the imaginary axis.
Math Workspace anchor: h-63dfb6a170d6b8b3 -/
theorem matrix_sign_spaces_isCompl (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) :
    IsCompl (matrix_sign_positive_space A) (matrix_sign_negative_space A) := by
  constructor
  · have hsign : Disjoint {z : ℂ | 0 < z.re} {z : ℂ | z.re < 0} := by
      apply Set.disjoint_left.mpr
      intro z hz₁ hz₂
      change 0 < z.re at hz₁
      change z.re < 0 at hz₂
      exact lt_asymm hz₁ hz₂
    exact (Module.End.independent_maxGenEigenspace A.mulVecLin).disjoint_biSup_biSup hsign
  · rw [codisjoint_iff]
    apply le_antisymm le_top
    rw [← Module.End.iSup_maxGenEigenspace_eq_top A.mulVecLin]
    apply iSup_le
    intro z
    rcases lt_trichotomy z.re 0 with hn | he | hp
    · exact le_sup_of_le_right (le_iSup_of_le z (le_iSup_of_le hn le_rfl))
    · have hz : Module.End.maxGenEigenspace A.mulVecLin z = ⊥ := by
        by_contra hb
        apply hA z _ he
        apply Module.End.hasEigenvalue_of_hasGenEigenvalue (k := Module.finrank ℂ (ι → ℂ))
        change Module.End.genEigenspace A.mulVecLin z (Module.finrank ℂ (ι → ℂ)) ≠ ⊥
        rwa [← Module.End.maxGenEigenspace_eq_genEigenspace_finrank]
      rw [hz]
      exact bot_le
    · exact le_sup_of_le_left (le_iSup_of_le z (le_iSup_of_le hp le_rfl))

/-- The sign on the actual coordinate space, built from its two spectral half-plane spaces.
Math Workspace anchor: h-63dfb6a170d6b8b3 -/
noncomputable def matrix_sign_operator (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) : Module.End ℂ (ι → ℂ) :=
  (matrix_sign_spaces_isCompl A hA).projection - (matrix_sign_spaces_isCompl A hA).symm.projection

/-- The sign acts by the indicated scalars on the two spectral half-plane subspaces.
Math Workspace anchor: h-63dfb6a170d6b8b3 -/
theorem matrix_sign_operator_action (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) :
    (∀ x ∈ matrix_sign_positive_space A, matrix_sign_operator A hA x = x) ∧
    (∀ x ∈ matrix_sign_negative_space A, matrix_sign_operator A hA x = -x) := by
  let H := matrix_sign_spaces_isCompl A hA
  constructor
  · intro x hx
    change H.projection x - H.symm.projection x = x
    rw [show H.projection x = x from H.projection_apply_left ⟨x,hx⟩,
      H.symm.projection_apply_eq_zero_iff.mpr hx, sub_zero]
  · intro x hx
    change H.projection x - H.symm.projection x = -x
    rw [H.projection_apply_eq_zero_iff.mpr hx,
      show H.symm.projection x = x from H.symm.projection_apply_left ⟨x,hx⟩, zero_sub]

/-- These two actions characterize the sign on the whole coordinate space.
Math Workspace anchor: h-63dfb6a170d6b8b3 -/
theorem matrix_sign_operator_unique (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0)
    (T : Module.End ℂ (ι → ℂ))
    (hp : ∀ x ∈ matrix_sign_positive_space A, T x = x)
    (hq : ∀ x ∈ matrix_sign_negative_space A, T x = -x) :
    T = matrix_sign_operator A hA := by
  let H := matrix_sign_spaces_isCompl A hA
  apply LinearMap.ext
  intro x
  rw [← H.projection_add_projection_eq_self x, map_add, map_add,
    hp _ (H.projection_apply_mem x), hq _ (H.symm.projection_apply_mem x),
    (matrix_sign_operator_action A hA).1 _ (H.projection_apply_mem x),
    (matrix_sign_operator_action A hA).2 _ (H.symm.projection_apply_mem x)]

variable [DecidableEq ι]

/-- The spectral sign expressed as a matrix in the original coordinate basis.
Math Workspace anchor: h-63dfb6a170d6b8b3 -/
noncomputable def matrix_sign (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) : Matrix ι ι ℂ :=
  LinearMap.toMatrixAlgEquiv' (matrix_sign_operator A hA)

/-- The positive spectral projection in the textbook's matrix formula.
Math Workspace anchor: h-63dfb6a170d6b8b3 -/
noncomputable def matrix_sign_positive_projection (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) : Matrix ι ι ℂ :=
  (2 : ℂ)⁻¹ • (1 + matrix_sign A hA)

/-- The negative spectral projection in the textbook's matrix formula.
Math Workspace anchor: h-63dfb6a170d6b8b3 -/
noncomputable def matrix_sign_negative_projection (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) : Matrix ι ι ℂ :=
  (2 : ℂ)⁻¹ • (1 - matrix_sign A hA)

omit [DecidableEq ι] in
private theorem matrix_sign_projection_sum_as_end (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) :
    (matrix_sign_spaces_isCompl A hA).projection +
      (matrix_sign_spaces_isCompl A hA).symm.projection = 1 :=
  LinearMap.ext (matrix_sign_spaces_isCompl A hA).projection_add_projection_eq_self

private theorem matrix_sign_positive_projection_eq (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) :
    matrix_sign_positive_projection A hA =
      LinearMap.toMatrixAlgEquiv' (matrix_sign_spaces_isCompl A hA).projection := by
  let H := matrix_sign_spaces_isCompl A hA
  have h : (2 : ℂ)⁻¹ • (1 + (H.projection - H.symm.projection)) = H.projection := by
    rw [← matrix_sign_projection_sum_as_end A hA]
    have hu : H.projection + H.symm.projection + (H.projection - H.symm.projection) =
        (2 : ℂ) • H.projection := by
      rw [two_smul]
      abel
    rw [hu, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  simpa only [matrix_sign_positive_projection, matrix_sign, matrix_sign_operator,
    map_smul, map_add, map_sub, map_one] using congrArg LinearMap.toMatrixAlgEquiv' h

private theorem matrix_sign_negative_projection_eq (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) :
    matrix_sign_negative_projection A hA =
      LinearMap.toMatrixAlgEquiv' (matrix_sign_spaces_isCompl A hA).symm.projection := by
  let H := matrix_sign_spaces_isCompl A hA
  have h : (2 : ℂ)⁻¹ • (1 - (H.projection - H.symm.projection)) = H.symm.projection := by
    rw [← matrix_sign_projection_sum_as_end A hA]
    have hu : H.projection + H.symm.projection - (H.projection - H.symm.projection) =
        (2 : ℂ) • H.symm.projection := by
      rw [two_smul]
      abel
    rw [hu, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  simpa only [matrix_sign_negative_projection, matrix_sign, matrix_sign_operator,
    map_smul, map_add, map_sub, map_one] using congrArg LinearMap.toMatrixAlgEquiv' h

/-- The actual two spectral matrices are idempotent, sum to the identity, and have
zero products in both orders.
Math Workspace anchor: h-63dfb6a170d6b8b3 -/
theorem matrix_sign_projection_identities (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) :
    let P := matrix_sign_positive_projection A hA
    let Q := matrix_sign_negative_projection A hA
    P * P = P ∧ Q * Q = Q ∧ P + Q = 1 ∧ P * Q = 0 ∧ Q * P = 0 := by
  dsimp only
  rw [matrix_sign_positive_projection_eq, matrix_sign_negative_projection_eq]
  let H := matrix_sign_spaces_isCompl A hA
  let e : Module.End ℂ (ι → ℂ) ≃ₐ[ℂ] Matrix ι ι ℂ := LinearMap.toMatrixAlgEquiv'
  have hPQ : H.projection * H.symm.projection = 0 := by
    apply LinearMap.ext
    intro x
    exact H.projection_apply_eq_zero_iff.mpr (H.symm.projection_apply_mem x)
  have hQP : H.symm.projection * H.projection = 0 := by
    apply LinearMap.ext
    intro x
    exact H.symm.projection_apply_eq_zero_iff.mpr (H.projection_apply_mem x)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [map_mul] using congrArg e H.projection_isIdempotentElem
  · simpa only [map_mul] using congrArg e H.symm.projection_isIdempotentElem
  · simpa only [map_add, map_one] using congrArg e (matrix_sign_projection_sum_as_end A hA)
  · simpa only [map_mul, map_zero] using congrArg e hPQ
  · simpa only [map_mul, map_zero] using congrArg e hQP

/-- The image and kernel of each actual spectral matrix are the prescribed generalized
spectral spaces.
Math Workspace anchor: h-63dfb6a170d6b8b3 -/
theorem matrix_sign_projection_range_ker (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) :
    let P := (matrix_sign_positive_projection A hA).mulVecLin
    let Q := (matrix_sign_negative_projection A hA).mulVecLin
    LinearMap.range P = matrix_sign_positive_space A ∧ LinearMap.ker P = matrix_sign_negative_space A ∧
    LinearMap.range Q = matrix_sign_negative_space A ∧ LinearMap.ker Q = matrix_sign_positive_space A := by
  dsimp only
  rw [matrix_sign_positive_projection_eq, matrix_sign_negative_projection_eq]
  let H := matrix_sign_spaces_isCompl A hA
  change LinearMap.range (Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' H.projection)) = _ ∧
    LinearMap.ker (Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' H.projection)) = _ ∧
    LinearMap.range (Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' H.symm.projection)) = _ ∧
    LinearMap.ker (Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' H.symm.projection)) = _
  simp only [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  exact ⟨H.projection_range, H.projection_ker, H.symm.projection_range, H.symm.projection_ker⟩

end MathLibrary.LinearAlgebra
