import MathLibrary.AffineProjectiveGeometry.ProjectiveConicTangents
import MathLibrary.AffineProjectiveGeometry.ProjectiveIncidenceTableExamples

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveConicPolarDefinition

open Module ProjectiveConicDefinition ProjectiveConicIncidence ProjectiveConicTangents
open ProjectivePlaneDuality ProjectiveIncidenceTables
open ProjectiveIncidenceTableExamples (coordinateLine)
open scoped Matrix

noncomputable section

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

/-- The symmetric nondegenerate pairing identifies homogeneous vectors with linear equations. -/
def polarDual (q : Equation) (hq : Nondegenerate q) : Coordinates ≃ₗ[ℝ] Dual ℝ Coordinates :=
  LinearMap.BilinForm.toDual (QuadraticMap.associated q.val) (associated_nondegenerate q hq)

/-- In the standard coordinates polar duality multiplies the representative column by `A`. -/
theorem polarDual_apply_eq_row (q : Equation) (hq : Nondegenerate q) (p : Coordinates) :
    polarDual q hq p = functionalFromRow (q.val.toMatrix' *ᵥ p) := by
  apply LinearMap.ext
  intro r
  change QuadraticMap.associated q.val p r = functionalFromRow (q.val.toMatrix' *ᵥ p) r
  rw [QuadraticMap.associated_isSymm ℝ q.val p r, associated_eq_dotProduct,
    dotProduct_comm, functionalFromRow_apply]

/-- A nonzero representative defines a nonzero polar equation. -/
theorem polarDual_ne_zero (q : Equation) (hq : Nondegenerate q) {p : Coordinates} (hp : p ≠ 0) :
    polarDual q hq p ≠ 0 := by
  intro h
  exact hp ((polarDual q hq).injective (h.trans (map_zero (polarDual q hq)).symm))

/-- Its polar coefficient column is nonzero. -/
theorem polarColumn_ne_zero (q : Equation) (hq : Nondegenerate q) {p : Coordinates} (hp : p ≠ 0) :
    q.val.toMatrix' *ᵥ p ≠ 0 := by
  intro h
  apply polarDual_ne_zero q hq hp
  rw [polarDual_apply_eq_row, h]
  exact LinearMap.ext fun r => by simp

private theorem det_isUnit (q : Equation) (hq : Nondegenerate q) : IsUnit q.val.toMatrix'.det :=
  isUnit_iff_ne_zero.mpr ((nondegenerate_iff_det_ne_zero q).mp hq)

/-- A nonzero equation column has a nonzero inverse image under `A`. -/
theorem inverseColumn_ne_zero (q : Equation) (hq : Nondegenerate q) {a : Coordinates} (ha : a ≠ 0) :
    (q.val.toMatrix')⁻¹ *ᵥ a ≠ 0 := by
  intro h
  have he := congrArg (fun v : Coordinates => q.val.toMatrix' *ᵥ v) h
  change q.val.toMatrix' *ᵥ ((q.val.toMatrix')⁻¹ *ᵥ a) = q.val.toMatrix' *ᵥ 0 at he
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (det_isUnit q hq),
    Matrix.one_mulVec, Matrix.mulVec_zero] at he
  exact ha he

/-- The inverse duality sends the equation with coefficient column `a` to `A⁻¹a`. -/
theorem polarDual_symm_apply_row (q : Equation) (hq : Nondegenerate q) (a : Coordinates) :
    (polarDual q hq).symm (functionalFromRow a) = (q.val.toMatrix')⁻¹ *ᵥ a := by
  apply (polarDual q hq).injective
  rw [LinearEquiv.apply_symm_apply, polarDual_apply_eq_row, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (det_isUnit q hq), Matrix.one_mulVec]

/-- Math Workspace anchor: h-b1bc9bada48b8231. The polar of a projective point is the line `B(p,-)=0`. -/
def polarLine (q : Equation) (hq : Nondegenerate q) (P : Projectivization ℝ Coordinates) : Line Coordinates :=
  tangentLine q hq P

/-- The pole of a line is the projective class of the inverse image of its equation. -/
def polarPoint (q : Equation) (hq : Nondegenerate q) (L : Line Coordinates) :
    Projectivization ℝ Coordinates :=
  Projectivization.map (polarDual q hq).symm.toLinearMap (polarDual q hq).symm.injective
    (dualPoint coordinates_finrank L)

/-- The polar line can be computed from any nonzero representative of its pole. -/
theorem polarLine_mk_eq_functional (q : Equation) (hq : Nondegenerate q) {p : Coordinates} (hp : p ≠ 0) :
    polarLine q hq (Projectivization.mk ℝ p hp) =
      functionalLine coordinates_finrank (polarDual q hq p) (polarDual_ne_zero q hq hp) := by
  apply Subtype.ext
  ext r
  change QuadraticMap.associated q.val (Projectivization.mk ℝ p hp).rep r = 0 ↔
    QuadraticMap.associated q.val p r = 0
  obtain ⟨k, hk⟩ := Projectivization.exists_smul_eq_mk_rep ℝ p hp
  rw [← hk]
  change QuadraticMap.associated q.val ((k : ℝ) • p) r = 0 ↔ _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right k.ne_zero]

/-- For a specified representative `p`, the polar line has coefficient column `Ap`. -/
theorem polarLine_mk_eq_coordinateLine (q : Equation) (hq : Nondegenerate q)
    {p : Coordinates} (hp : p ≠ 0) :
    polarLine q hq (Projectivization.mk ℝ p hp) =
      coordinateLine (q.val.toMatrix' *ᵥ p) (polarColumn_ne_zero q hq hp) := by
  rw [polarLine_mk_eq_functional]
  apply Subtype.ext
  change (polarDual q hq p).ker = (functionalFromRow (q.val.toMatrix' *ᵥ p)).ker
  rw [polarDual_apply_eq_row]

/-- For a specified equation coefficient column `a`, the pole is `[A⁻¹a]`. -/
theorem polarPoint_coordinateLine (q : Equation) (hq : Nondegenerate q)
    {a : Coordinates} (ha : a ≠ 0) :
    polarPoint q hq (coordinateLine a ha) =
      Projectivization.mk ℝ ((q.val.toMatrix')⁻¹ *ᵥ a) (inverseColumn_ne_zero q hq ha) := by
  have hf := functionalFromRow_ne_zero ha
  have he := (dualPoint_eq_mk_iff coordinates_finrank (coordinateLine a ha) (functionalFromRow a) hf).mpr rfl
  rw [polarPoint, he, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul]; exact (polarDual_symm_apply_row q hq a).symm⟩

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveConicPolarDefinition
