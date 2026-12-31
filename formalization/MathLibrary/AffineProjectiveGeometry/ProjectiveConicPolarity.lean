import MathLibrary.AffineProjectiveGeometry.ProjectiveConicPolarDefinition

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveConicPolarity

open ProjectiveConicDefinition ProjectiveConicIncidence ProjectiveConicTangents
open ProjectiveConicPolarDefinition ProjectivePlaneDuality
open scoped Matrix

noncomputable section

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

/-- Math Workspace anchor: h-00d8acbc2ec78b63. The pole of the polar line is the original point. -/
theorem polarPoint_polarLine (q : Equation) (hq : Nondegenerate q) (P : Projectivization ℝ Coordinates) :
    polarPoint q hq (polarLine q hq P) = P := by
  let f := polarDual q hq P.rep
  have hf : f ≠ 0 := polarDual_ne_zero q hq P.rep_nonzero
  have he := (dualPoint_eq_mk_iff coordinates_finrank (polarLine q hq P) f hf).mpr rfl
  calc
    polarPoint q hq (polarLine q hq P) = Projectivization.mk ℝ P.rep P.rep_nonzero := by
      rw [polarPoint, he, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
      refine ⟨1, ?_⟩
      change 1 • P.rep = (polarDual q hq).symm (polarDual q hq P.rep)
      rw [one_smul, LinearEquiv.symm_apply_apply]
    _ = P := Projectivization.mk_rep P

/-- The polar line of the pole is the original line. -/
theorem polarLine_polarPoint (q : Equation) (hq : Nondegenerate q) (L : Line Coordinates) :
    polarLine q hq (polarPoint q hq L) = L := by
  let D := dualPoint coordinates_finrank L
  let e := polarDual q hq
  have hp : e.symm D.rep ≠ 0 := fun h => D.rep_nonzero (e.symm.injective (h.trans (map_zero e.symm).symm))
  have he : polarPoint q hq L = Projectivization.mk ℝ (e.symm D.rep) hp := by
    change Projectivization.map e.symm.toLinearMap e.symm.injective D = _
    conv_lhs => rw [← Projectivization.mk_rep D, Projectivization.map_mk]
    rfl
  rw [he, polarLine_mk_eq_functional]
  apply Subtype.ext
  change (e (e.symm D.rep)).ker = L.val
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg Subtype.val (functionalLine_dualPoint coordinates_finrank L)

/-- Symmetry of the pairing exchanges point membership in the two polar lines. -/
theorem polar_incidence_reciprocal (q : Equation) (hq : Nondegenerate q)
    (P Q : Projectivization ℝ Coordinates) : Incident Q (polarLine q hq P) ↔ Incident P (polarLine q hq Q) := by
  rw [polarLine, polarLine, incident_tangentLine_iff, incident_tangentLine_iff,
    QuadraticMap.associated_isSymm ℝ q.val P.rep Q.rep]

/-- The real points of tangency for lines through `P` form the intersection with its polar line. -/
theorem contact_points_eq_intersection (q : Equation) (hq : Nondegenerate q)
    (P : Projectivization ℝ Coordinates) :
    {X | X ∈ conic q ∧ ∃ L, IsTangent q X L ∧ Incident P L} =
      conic q ∩ (↑(polarLine q hq P).val.projectivization : Set (Projectivization ℝ Coordinates)) := by
  ext X
  change (X ∈ conic q ∧ ∃ L, IsTangent q X L ∧ Incident P L) ↔
    (X ∈ conic q ∧ Incident X (polarLine q hq P))
  constructor
  · rintro ⟨hX, L, hL, hP⟩
    have he : L = polarLine q hq X := (tangent_iff_eq_tangentLine q hq hX L).mp hL
    exact ⟨hX, (polar_incidence_reciprocal q hq X P).mp (he ▸ hP)⟩
  · rintro ⟨hX, hP⟩
    exact ⟨hX, polarLine q hq X, (tangent_iff_eq_tangentLine q hq hX _).mpr rfl,
      (polar_incidence_reciprocal q hq P X).mp hP⟩

/-- Under the new coordinates `r'=Mr`, the equation is evaluated on `M⁻¹r'`. -/
def changeEquation (q : Equation) (M : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Equation := by
  refine ⟨q.val.comp (Matrix.toLin' (M⁻¹).val), ?_⟩
  intro h
  apply q.property
  apply QuadraticMap.ext
  intro r
  have he := DFunLike.congr_fun h (M.val *ᵥ r)
  change q.val ((M⁻¹).val *ᵥ (M.val *ᵥ r)) = 0 at he
  rwa [Matrix.mulVec_mulVec, M.inv_mul, Matrix.one_mulVec] at he

/-- The old and new equations have equal values at their corresponding coordinate columns. -/
theorem changeEquation_apply (q : Equation) (M : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (r : Coordinates) : (changeEquation q M).val (M.val *ᵥ r) = q.val r := by
  change q.val ((M⁻¹).val *ᵥ (M.val *ᵥ r)) = q.val r
  rw [Matrix.mulVec_mulVec, M.inv_mul, Matrix.one_mulVec]

/-- The coefficient matrix in the new coordinates is `M⁻ᵀ A M⁻¹`. -/
theorem changeEquation_matrix (q : Equation) (M : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    (changeEquation q M).val.toMatrix' = (M⁻¹).valᵀ * q.val.toMatrix' * (M⁻¹).val := by
  change (q.val.comp (Matrix.toLin' (M⁻¹).val)).toMatrix' = _
  rw [QuadraticMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']

/-- The new coefficient matrix is invertible exactly when the original was invertible. -/
theorem changeEquation_nondegenerate (q : Equation) (M : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    Nondegenerate (changeEquation q M) ↔ Nondegenerate q := by
  rw [nondegenerate_iff_det_ne_zero, nondegenerate_iff_det_ne_zero, changeEquation_matrix,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  simp [M.det_ne_zero]

/-- The polar of the moved point has coefficient column `M⁻ᵀAp`. -/
theorem changeEquation_polarColumn (q : Equation) (M : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (p : Coordinates) : (changeEquation q M).val.toMatrix' *ᵥ (M.val *ᵥ p) =
      (M⁻¹).valᵀ *ᵥ (q.val.toMatrix' *ᵥ p) := by
  have he : (M⁻¹).val *ᵥ (M.val *ᵥ p) = p := by
    rw [Matrix.mulVec_mulVec, M.inv_mul, Matrix.one_mulVec]
  rw [changeEquation_matrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he]

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveConicPolarity
