import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveCoordinateChanges

open Module
open scoped Matrix

noncomputable section

variable {ι : Type*} [Fintype ι]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The change-of-basis matrix has the new basis vectors as columns in the old basis. -/
def basisChange [DecidableEq ι] (b c : Basis ι ℝ V) : Matrix.GeneralLinearGroup ι ℝ :=
  ⟨b.toMatrix c, c.toMatrix b, b.toMatrix_mul_toMatrix_flip c, c.toMatrix_mul_toMatrix_flip b⟩

/-- The coefficients of a functional are its values on the chosen basis. -/
def equationRow (b : Basis ι ℝ V) (f : Dual ℝ V) : ι → ℝ := fun i => f (b i)

/-- Evaluating a functional is the row times the coordinate column. -/
theorem evaluation_eq_dotProduct (b : Basis ι ℝ V) (f : Dual ℝ V) (v : V) :
    f v = equationRow b f ⬝ᵥ (b.repr v : ι → ℝ) := by
  have h := congrArg f (b.sum_repr v)
  simpa only [equationRow, dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm] using h.symm

variable [DecidableEq ι]

/-- In the new basis, the column of the same vector is multiplied by the inverse change of basis. -/
theorem changeBasis_column (b c : Basis ι ℝ V) (v : V) :
    (c.repr v : ι → ℝ) = ((basisChange b c)⁻¹).val *ᵥ (b.repr v : ι → ℝ) :=
  (b.toMatrix_mulVec_repr c v).symm

/-- In the new basis, the row of the same functional is multiplied by the change of basis. -/
theorem changeBasis_row (b c : Basis ι ℝ V) (f : Dual ℝ V) :
    equationRow c f = equationRow b f ᵥ* (basisChange b c).val := by
  funext j
  exact evaluation_eq_dotProduct b f (c j)

/-- Multiplying a nonzero column by an invertible matrix preserves nonvanishing. -/
theorem column_mul_ne_zero (A : Matrix.GeneralLinearGroup ι ℝ) {u : ι → ℝ} (hu : u ≠ 0) :
    A.val *ᵥ u ≠ 0 := by
  intro he
  have h := congrArg (fun v : ι → ℝ => (A⁻¹).val *ᵥ v) he
  change (A⁻¹).val *ᵥ A.val *ᵥ u = (A⁻¹).val *ᵥ 0 at h
  rw [Matrix.mulVec_mulVec, A.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact hu h

/-- Multiplying a nonzero row by an invertible matrix preserves nonvanishing. -/
theorem row_mul_ne_zero (A : Matrix.GeneralLinearGroup ι ℝ) {a : ι → ℝ} (ha : a ≠ 0) :
    a ᵥ* A.val ≠ 0 := by
  intro he
  have h := congrArg (fun r : ι → ℝ => r ᵥ* (A⁻¹).val) he
  change a ᵥ* A.val ᵥ* (A⁻¹).val = 0 ᵥ* (A⁻¹).val at h
  rw [Matrix.vecMul_vecMul, A.mul_inv, Matrix.vecMul_one, Matrix.zero_vecMul] at h
  exact ha h

/-- Math Workspace anchor: h-2c999ad32cbe8cd2. The basis change preserves the row-column pairing. -/
theorem changeBasis_pairing (S : Matrix.GeneralLinearGroup ι ℝ) (a u : ι → ℝ) :
    (a ᵥ* S.val) ⬝ᵥ ((S⁻¹).val *ᵥ u) = a ⬝ᵥ u := by
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, S.mul_inv, Matrix.one_mulVec]

/-- Moving the figure preserves the product when the row is transported by the inverse matrix. -/
theorem move_pairing (A : Matrix.GeneralLinearGroup ι ℝ) (a u : ι → ℝ) :
    (a ᵥ* (A⁻¹).val) ⬝ᵥ (A.val *ᵥ u) = a ⬝ᵥ u := by
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, A.inv_mul, Matrix.one_mulVec]

/-- The specified matrix moves vectors in the fixed coordinate basis. -/
def motion (b : Basis ι ℝ V) (A : Matrix.GeneralLinearGroup ι ℝ) : V ≃ₗ[ℝ] V :=
  b.equivFun.trans ((Matrix.GeneralLinearGroup.toLin A).toLinearEquiv.trans b.equivFun.symm)

/-- Moving the vector multiplies its column by the matrix in the fixed basis. -/
theorem motion_column (b : Basis ι ℝ V) (A : Matrix.GeneralLinearGroup ι ℝ) (v : V) :
    (b.repr (motion b A v) : ι → ℝ) = A.val *ᵥ (b.repr v : ι → ℝ) := by
  change b.equivFun (b.equivFun.symm ((Matrix.GeneralLinearGroup.toLin A).toLinearEquiv (b.equivFun v))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem inverse_motion_column (b : Basis ι ℝ V) (A : Matrix.GeneralLinearGroup ι ℝ) (v : V) :
    (b.repr ((motion b A).symm v) : ι → ℝ) = (A⁻¹).val *ᵥ (b.repr v : ι → ℝ) := by
  have he := motion_column b A ((motion b A).symm v)
  rw [LinearEquiv.apply_symm_apply] at he
  rw [he, Matrix.mulVec_mulVec, A.inv_mul, Matrix.one_mulVec]

/-- The new equation is the old functional evaluated on the inverse image. -/
def movedEquation (T : V ≃ₗ[ℝ] V) (f : Dual ℝ V) : Dual ℝ V := f.comp T.symm.toLinearMap

/-- The kernel of the moved equation is precisely the image of the original kernel. -/
theorem movedEquation_ker (T : V ≃ₗ[ℝ] V) (f : Dual ℝ V) :
    (movedEquation T f).ker = f.ker.map T.toLinearMap := by
  ext v
  rw [movedEquation, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mem_map]
  constructor
  · intro h
    exact ⟨T.symm v, h, T.apply_symm_apply v⟩
  · rintro ⟨w, hw, rfl⟩
    simpa using hw

/-- The moved equation takes the old value at a moved vector. -/
theorem movedEquation_apply (T : V ≃ₗ[ℝ] V) (f : Dual ℝ V) (v : V) : movedEquation T f (T v) = f v := by
  simp [movedEquation]

/-- Moving the figure multiplies the equation row by the inverse matrix in the fixed basis. -/
theorem motion_row (b : Basis ι ℝ V) (A : Matrix.GeneralLinearGroup ι ℝ) (f : Dual ℝ V) :
    equationRow b (movedEquation (motion b A) f) = equationRow b f ᵥ* (A⁻¹).val := by
  funext j
  change f ((motion b A).symm (b j)) = _
  rw [evaluation_eq_dotProduct b, inverse_motion_column, Matrix.dotProduct_mulVec, Basis.repr_self]
  rw [Finsupp.single_eq_pi_single, dotProduct_single_one]

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveCoordinateChanges
