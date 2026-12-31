import MathLibrary.AffineProjectiveGeometry.PencilPerspectiveCharacterization
import MathLibrary.AffineProjectiveGeometry.PencilCenterCounterexample

namespace MathLibrary.AffineProjectiveGeometry.PencilPerspectiveCounterexample

open Module ProjectivePlaneDuality ProjectiveCoordinateChanges ProjectiveDualMotion ProjectiveIncidenceTables
open PencilParameterSpaces PencilPerspectiveCharacterization
open ProjectiveDualTransversal (embedPoint embedPoint_liftPoint)
open ProjectiveIncidenceTableExamples (coordinateLine mk_incident_coordinateLine_iff)
open PencilCenterCounterexample (baseLine)
open scoped Matrix

noncomputable section

private abbrev PlaneCoords := Fin 3 → ℝ

attribute [local simp] Matrix.cons_val_two

private def e₁ : PlaneCoords := ![1, 0, 0]
private def e₂ : PlaneCoords := ![0, 1, 0]
private def e₃ : PlaneCoords := ![0, 0, 1]

private theorem basis_vector_ne {v : PlaneCoords} (i : Fin 3) (h : v i ≠ 0) : v ≠ 0 :=
  fun he => h (congrFun he i)

private theorem e₁_ne : e₁ ≠ 0 := basis_vector_ne 0 (by norm_num [e₁])
private theorem e₃_ne : e₃ ≠ 0 := basis_vector_ne 2 (by norm_num [e₃])

private def cyclicMatrix : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], !![0, 0, 1; 1, 0, 0; 0, 1, 0], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]⟩

private def cyclicMotion : PlaneCoords ≃ₗ[ℝ] PlaneCoords := (Matrix.GeneralLinearGroup.toLin cyclicMatrix).toLinearEquiv

private theorem cyclicMotion_apply (v : PlaneCoords) : cyclicMotion v = ![v 1, v 2, v 0] := by
  change cyclicMatrix.val *ᵥ v = _
  funext i
  fin_cases i <;> simp [cyclicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem cyclicMotion_inverse (v : PlaneCoords) : cyclicMotion.symm v = ![v 2, v 0, v 1] := by
  apply cyclicMotion.injective
  rw [LinearEquiv.apply_symm_apply, cyclicMotion_apply]
  funext i
  fin_cases i <;> rfl

/-- The source line of the counterexample is the projectivized `e₁,e₂` plane. -/
def counterSource : Line PlaneCoords := coordinateLine e₃ e₃_ne

/-- The target line of the counterexample is the actual linear image of the source. -/
def counterTarget : Line PlaneCoords := lineMotion cyclicMotion counterSource

/-- The target is the projectivized `e₁,e₃` plane. -/
theorem counterTarget_baseLine : counterTarget = baseLine := by
  apply Subtype.ext
  change (functionalFromRow e₃).ker.map cyclicMotion.toLinearMap = (functionalFromRow e₂).ker
  have he : movedEquation cyclicMotion (functionalFromRow e₃) = functionalFromRow e₂ := by
    apply LinearMap.ext
    intro v
    change functionalFromRow e₃ (cyclicMotion.symm v) = functionalFromRow e₂ v
    rw [cyclicMotion_inverse]
    simp [e₂, e₃, dotProduct, Fin.sum_univ_three]
  rw [← movedEquation_ker, he]

/-- The original and image two-dimensional spaces are the two specified coordinate spans. -/
theorem counter_spans : counterSource.val = Submodule.span ℝ {e₁, e₂} ∧ counterTarget.val = Submodule.span ℝ {e₁, e₃} := by
  rw [counterTarget_baseLine]
  constructor
  · apply le_antisymm
    · intro v hv
      have h : v 2 = 0 := by
        simpa [e₃, dotProduct, Fin.sum_univ_three] using (show functionalFromRow e₃ v = 0 from hv)
      have he : v 0 • e₁ + v 1 • e₂ = v := by
        funext i
        fin_cases i <;> simp [e₁, e₂, h, smul_eq_mul]
      rw [← he]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · apply Submodule.span_le.mpr
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl <;> change functionalFromRow e₃ _ = 0 <;>
        norm_num [e₁, e₂, e₃, dotProduct, Fin.sum_univ_three]
  · apply le_antisymm
    · intro v hv
      have h : v 1 = 0 := by
        simpa [e₂, dotProduct, Fin.sum_univ_three] using (show functionalFromRow e₂ v = 0 from hv)
      have he : v 0 • e₁ + v 2 • e₃ = v := by
        funext i
        fin_cases i <;> simp [e₁, e₃, h, smul_eq_mul]
      rw [← he]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · apply Submodule.span_le.mpr
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl <;> change functionalFromRow e₂ _ = 0 <;>
        norm_num [e₁, e₂, e₃, dotProduct, Fin.sum_univ_three]

/-- The stated ambient map sends `e₁` to `e₃` and `e₂` to `e₁`. -/
theorem counter_basis_images : cyclicMotion e₁ = e₃ ∧ cyclicMotion e₂ = e₁ := by
  constructor <;> rw [cyclicMotion_apply] <;> rfl

/-- The actual counterexample projective correspondence. -/
def counterCorrespondence : PointRow counterSource ≃ PointRow counterTarget :=
  rowCorrespondence (lineMotionEquiv cyclicMotion counterSource)

/-- The counterexample is indeed induced by a linear equivalence of the line spaces. -/
theorem counter_is_projective : IsProjectiveCorrespondence
    (fun P => (pointRowParameters counterTarget).symm (counterCorrespondence (pointRowParameters counterSource P))) := by
  refine ⟨counterSource.property, counterTarget.property, lineMotionEquiv cyclicMotion counterSource, ?_⟩
  funext P
  simp only [counterCorrespondence, rowCorrespondence, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The common point of the two base lines is `[e₁]`. -/
def counterCommon : Projectivization ℝ PlaneCoords := Projectivization.mk ℝ e₁ e₁_ne

private theorem counterCommon_source : Incident counterCommon counterSource := by
  simp [counterCommon, counterSource, e₁, e₃, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]

private theorem counterCommon_target : Incident counterCommon counterTarget := by
  rw [counterTarget_baseLine]
  simp [counterCommon, baseLine, e₁, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]

/-- The common point is sent to `[e₃]` by the given linear correspondence. -/
theorem counter_common_image : (counterCorrespondence ⟨counterCommon, counterCommon_source⟩).val = Projectivization.mk ℝ e₃ e₃_ne := by
  change embedPoint (lineMotion cyclicMotion counterSource) (projectivizeEquiv (lineMotionEquiv cyclicMotion counterSource)
    ((pointRowParameters counterSource).symm ⟨counterCommon, counterCommon_source⟩)) = _
  rw [lineMotion_embed, pointRowParameters_symm_apply, embedPoint_liftPoint]
  change projectivizeEquiv cyclicMotion (Projectivization.mk ℝ e₁ e₁_ne) = _
  rw [projectivizeEquiv_mk]
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by rw [one_smul, counter_basis_images.1]⟩

/-- The example has no center because it moves the common point from `[e₁]` to `[e₃]`. -/
theorem counter_no_center : ¬ ∃ C, IsProjectionCenter counterSource counterTarget counterCorrespondence C := by
  rintro ⟨C, hC⟩
  have hDim : finrank ℝ PlaneCoords = 3 := by norm_num [PlaneCoords, Module.finrank_pi]
  have he := center_fixes_common hDim counterCorrespondence hC counterCommon_source counterCommon_target
  rw [counter_common_image] at he
  change Projectivization.mk ℝ e₃ e₃_ne = Projectivization.mk ℝ e₁ e₁_ne at he
  rw [Projectivization.mk_eq_mk_iff'] at he
  obtain ⟨r, hr⟩ := he
  have h := congrFun hr 2
  norm_num [e₁, e₃, smul_eq_mul] at h

end

end MathLibrary.AffineProjectiveGeometry.PencilPerspectiveCounterexample
