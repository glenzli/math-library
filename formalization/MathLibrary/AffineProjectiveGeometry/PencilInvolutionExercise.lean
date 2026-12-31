import MathLibrary.AffineProjectiveGeometry.PencilSectionExample
import MathLibrary.AffineProjectiveGeometry.ProjectiveJoiningAndSection
import MathLibrary.AffineProjectiveGeometry.ProjectiveRankExamples

namespace MathLibrary.AffineProjectiveGeometry.PencilInvolutionExercise

open Module ProjectivePlaneDuality ProjectiveCoordinateChanges ProjectiveJoiningAndSection PencilParameterSpaces
open ProjectiveCrossRatio
open ProjectiveDualTransversal (embedPoint)
open PencilCenterCounterexample (baseLine)
open PencilSectionExample (baseParameterEquiv baseParameter_value)
open ProjectiveIncidenceTableExamples (coordinateLine mk_incident_coordinateLine_iff)
open ProjectiveRankExamples (coordinateBasis)
open scoped Matrix

noncomputable section

private abbrev PlaneCoords := Fin 3 → ℝ

attribute [local simp] Matrix.cons_val_two

private theorem plane_ne_zero {v : PlaneCoords} (i : Fin 3) (h : v i ≠ 0) : v ≠ 0 :=
  fun he => h (congrFun he i)

/-- The second base line is `x=0`. -/
def secondLine : Line PlaneCoords := coordinateLine ![1, 0, 0] (plane_ne_zero 0 (by norm_num))

/-- The original vector on the first base in the coordinates `(x,z)`. -/
def leftVector (w : Coordinates) : PlaneCoords := ![w 0, 0, w 1]

/-- The original vector on the second base in the coordinates `(y,z)`. -/
def rightVector (w : Coordinates) : PlaneCoords := ![0, w 0, w 1]

private theorem leftVector_ne {w : Coordinates} (hw : w ≠ 0) : leftVector w ≠ 0 := by
  intro h
  apply hw
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 2

private theorem rightVector_ne {w : Coordinates} (hw : w ≠ 0) : rightVector w ≠ 0 := by
  intro h
  apply hw
  funext i
  fin_cases i
  · exact congrFun h 1
  · exact congrFun h 2

private def leftPoint (w : Coordinates) (hw : w ≠ 0) : PointRow baseLine :=
  ⟨Projectivization.mk ℝ (leftVector w) (leftVector_ne hw), by
    simp [leftVector, baseLine, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]⟩

private def rightPoint (w : Coordinates) (hw : w ≠ 0) : PointRow secondLine :=
  ⟨Projectivization.mk ℝ (rightVector w) (rightVector_ne hw), by
    simp [rightVector, secondLine, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]⟩

/-- The chosen parametrization covers every point of the first base line. -/
def leftParameter : Point ≃ PointRow baseLine :=
  (projectivizeEquiv baseParameterEquiv).trans (pointRowParameters baseLine)

private theorem leftParameter_mk (w : Coordinates) (hw : w ≠ 0) :
    leftParameter (Projectivization.mk ℝ w hw) = leftPoint w hw := by
  apply Subtype.ext
  change embedPoint baseLine (projectivizeEquiv baseParameterEquiv (Projectivization.mk ℝ w hw)) = _
  rw [projectivizeEquiv_mk, embedPoint, Projectivization.map_mk]
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  exact ⟨1, by rw [one_smul]; exact (baseParameter_value w).symm⟩

private def cVector : PlaneCoords := ![1, 1, 1]
private def dVector : PlaneCoords := ![1, -1, 1]

private theorem c_ne : cVector ≠ 0 := plane_ne_zero 0 (by norm_num [cVector])
private theorem d_ne : dVector ≠ 0 := plane_ne_zero 0 (by norm_num [dVector])

private theorem c_off_left : cVector ∉ baseLine.val := by
  intro h
  have he := (mk_incident_iff c_ne baseLine).mpr h
  norm_num [cVector, baseLine, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three] at he

private theorem c_off_right : cVector ∉ secondLine.val := by
  intro h
  have he := (mk_incident_iff c_ne secondLine).mpr h
  norm_num [cVector, secondLine, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three] at he

private theorem d_off_left : dVector ∉ baseLine.val := by
  intro h
  have he := (mk_incident_iff d_ne baseLine).mpr h
  norm_num [dVector, baseLine, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three] at he

private theorem d_off_right : dVector ∉ secondLine.val := by
  intro h
  have he := (mk_incident_iff d_ne secondLine).mpr h
  norm_num [dVector, secondLine, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three] at he

/-- Project from the first line to the second through `[1:1:1]`. -/
def firstProjection : PointRow baseLine ≃ PointRow secondLine :=
  centralProjection coordinateBasis baseLine secondLine c_ne c_off_left c_off_right

/-- Project back through `[1:-1:1]`. -/
def secondProjection : PointRow secondLine ≃ PointRow baseLine :=
  centralProjection coordinateBasis secondLine baseLine d_ne d_off_right d_off_left

/-- Coordinates of the first section on the second base. -/
def firstCoords (w : Coordinates) : Coordinates := ![w 0, w 0 - w 1]

/-- Coordinates of the second section back on the first base. -/
def secondCoords (w : Coordinates) : Coordinates := ![w 0, w 0 + w 1]

private theorem firstCoords_ne {w : Coordinates} (hw : w ≠ 0) : firstCoords w ≠ 0 := by
  intro he
  have h0 : w 0 = 0 := congrFun he 0
  have h1 : w 0 - w 1 = 0 := congrFun he 1
  apply hw
  funext i
  fin_cases i
  · exact h0
  · exact (show w 1 = 0 by linarith only [h0, h1])

private theorem secondCoords_ne {w : Coordinates} (hw : w ≠ 0) : secondCoords w ≠ 0 := by
  intro he
  have h0 : w 0 = 0 := congrFun he 0
  have h1 : w 0 + w 1 = 0 := congrFun he 1
  apply hw
  funext i
  fin_cases i
  · exact h0
  · exact (show w 1 = 0 by linarith only [h0, h1])

/-- The first actual projection has coordinates `[u:u-v]`, using the unique geometric intersection. -/
theorem first_projection_representative (w : Coordinates) (hw : w ≠ 0) :
    firstProjection (leftPoint w hw) = rightPoint (firstCoords w) (firstCoords_ne hw) := by
  let P := leftPoint w hw
  let Q := rightPoint (firstCoords w) (firstCoords_ne hw)
  let M := centerJoin coordinateBasis baseLine c_ne c_off_left P
  have hOld : leftVector w ∈ M.val.val := (mk_incident_iff (leftVector_ne hw) M.val).mp
    (centerJoin_incident coordinateBasis baseLine c_ne c_off_left P)
  have hc : cVector ∈ M.val.val := (mk_incident_iff c_ne M.val).mp M.property
  have hvec : rightVector (firstCoords w) = w 0 • cVector - leftVector w := by
    funext i
    fin_cases i <;> simp [rightVector, firstCoords, cVector, leftVector, smul_eq_mul]
  have hQ : Incident Q.val M.val := (mk_incident_iff (rightVector_ne (firstCoords_ne hw)) M.val).mpr
    (hvec.symm ▸ M.val.val.sub_mem (M.val.val.smul_mem (w 0) hc) hOld)
  exact Subtype.ext (((centralProjection_incident coordinateBasis baseLine secondLine c_ne c_off_left c_off_right P Q.val).mp
    ⟨hQ, Q.property⟩).symm)

/-- The actual projection back has coordinates `[s:s+t]`. -/
theorem second_projection_representative (w : Coordinates) (hw : w ≠ 0) :
    secondProjection (rightPoint w hw) = leftPoint (secondCoords w) (secondCoords_ne hw) := by
  let P := rightPoint w hw
  let Q := leftPoint (secondCoords w) (secondCoords_ne hw)
  let M := centerJoin coordinateBasis secondLine d_ne d_off_right P
  have hOld : rightVector w ∈ M.val.val := (mk_incident_iff (rightVector_ne hw) M.val).mp
    (centerJoin_incident coordinateBasis secondLine d_ne d_off_right P)
  have hd : dVector ∈ M.val.val := (mk_incident_iff d_ne M.val).mp M.property
  have hvec : leftVector (secondCoords w) = rightVector w + w 0 • dVector := by
    funext i
    fin_cases i <;> simp [rightVector, secondCoords, dVector, leftVector, smul_eq_mul, add_comm]
  have hQ : Incident Q.val M.val := (mk_incident_iff (leftVector_ne (secondCoords_ne hw)) M.val).mpr
    (hvec.symm ▸ M.val.val.add_mem hOld (M.val.val.smul_mem (w 0) hd))
  exact Subtype.ext (((centralProjection_incident coordinateBasis secondLine baseLine d_ne d_off_right d_off_left P Q.val).mp
    ⟨hQ, Q.property⟩).symm)

/-- The composite is represented by the indicated invertible matrix. -/
def compositeMatrix : ProjectiveMatrix :=
  ⟨!![1, 0; 2, -1], !![1, 0; 2, -1], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]⟩

/-- Coordinates of the composite section on the original base. -/
def compositeCoords (w : Coordinates) : Coordinates := ![w 0, 2 * w 0 - w 1]

/-- The matrix sends `(u,v)` to `(u,2u-v)`. -/
theorem compositeMatrix_column (w : Coordinates) : compositeMatrix.val *ᵥ w = compositeCoords w := by
  funext i
  fin_cases i <;> simp [compositeMatrix, compositeCoords, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

private theorem compositeCoords_ne {w : Coordinates} (hw : w ≠ 0) : compositeCoords w ≠ 0 := by
  rw [← compositeMatrix_column]
  exact column_mul_ne_zero compositeMatrix hw

private theorem composite_mk (w : Coordinates) (hw : w ≠ 0) :
    transform compositeMatrix (Projectivization.mk ℝ w hw) = Projectivization.mk ℝ (compositeCoords w) (compositeCoords_ne hw) := by
  rw [transform_mk]
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  exact ⟨1, by rw [one_smul, compositeMatrix_column]⟩

/-- The displayed matrix represents the actual composition of the two geometric projections. -/
theorem composite_projection (P : Point) :
    secondProjection (firstProjection (leftParameter P)) = leftParameter (transform compositeMatrix P) := by
  induction P using Projectivization.ind with
  | h w hw =>
    rw [leftParameter_mk, first_projection_representative, second_projection_representative, composite_mk, leftParameter_mk]
    have he : secondCoords (firstCoords w) = compositeCoords w := by
      funext i
      fin_cases i
      · rfl
      · simp [firstCoords, secondCoords, compositeCoords]
        ring
    apply Subtype.ext
    change Projectivization.mk ℝ (leftVector (secondCoords (firstCoords w))) _ = Projectivization.mk ℝ (leftVector (compositeCoords w)) _
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by rw [one_smul, he]⟩

/-- The square of the composite matrix is the identity matrix. -/
theorem compositeMatrix_square : compositeMatrix * compositeMatrix = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [compositeMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

/-- The square of the actual projective transformation is the identity. -/
theorem composite_involution : Function.Involutive (transform compositeMatrix) := by
  intro P
  rw [← transform_mul, compositeMatrix_square, transform_one]

/-- The original geometric two-step map is also an involution on the first base line. -/
theorem geometric_composite_involution : Function.Involutive (secondProjection ∘ firstProjection) := by
  intro P
  obtain ⟨X, rfl⟩ := leftParameter.surjective P
  simp only [Function.comp_apply, composite_projection]
  exact congrArg leftParameter (composite_involution X)

private theorem fixed_vector_iff (w : Coordinates) (hw : w ≠ 0) :
    transform compositeMatrix (Projectivization.mk ℝ w hw) = Projectivization.mk ℝ w hw ↔ w 0 = 0 ∨ w 1 = w 0 := by
  rw [composite_mk, ← bracket_eq_zero_iff (compositeCoords_ne hw) hw]
  have h : bracket (compositeCoords w) w = 2 * w 0 * (w 1 - w 0) := by
    simp [bracket, compositeCoords]
    ring
  rw [h]
  simp [mul_eq_zero, sub_eq_zero]

/-- The only fixed points are the finite points `0` and `1`. -/
theorem fixed_points (P : Point) : transform compositeMatrix P = P ↔ P = finite 0 ∨ P = finite 1 := by
  constructor
  · induction P using Projectivization.ind with
    | h w hw =>
      intro h
      rcases (fixed_vector_iff w hw).mp h with h₀ | h₁
      · left
        apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
        refine ⟨w 1, funext fun i => ?_⟩
        fin_cases i <;> simp [h₀, smul_eq_mul]
      · right
        apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
        refine ⟨w 0, funext fun i => ?_⟩
        fin_cases i <;> simp [h₁, smul_eq_mul]
  · rintro (rfl | rfl)
    · exact (fixed_vector_iff ![0, 1] (finiteRep_ne_zero 0)).mpr (Or.inl rfl)
    · exact (fixed_vector_iff ![1, 1] (finiteRep_ne_zero 1)).mpr (Or.inr rfl)

/-- The point at infinity is mapped to the finite coordinate `1/2`. -/
theorem infinity_image : transform compositeMatrix infinity = finite (1 / 2) := by
  rw [infinity, composite_mk, mk_eq_finite (compositeCoords_ne infinityRep_ne_zero)]
  · norm_num [compositeCoords]
  · norm_num [compositeCoords]

/-- The two fixed points and any nonfixed point with its image form four distinct points. -/
theorem harmonic_four_distinct (P : Point) (h : transform compositeMatrix P ≠ P) :
    FourDistinct (finite 0) (finite 1) P (transform compositeMatrix P) := by
  have h₀ : P ≠ finite 0 := fun he => h ((fixed_points P).mpr (Or.inl he))
  have h₁ : P ≠ finite 1 := fun he => h ((fixed_points P).mpr (Or.inr he))
  have hF₀ := (fixed_points (finite 0)).mpr (Or.inl rfl)
  have hF₁ := (fixed_points (finite 1)).mpr (Or.inr rfl)
  refine ⟨fun he => zero_ne_one ((finite_eq_finite_iff 0 1).mp he), h₀.symm, ?_, h₁.symm, ?_, h.symm⟩
  · intro he
    exact h₀ ((transform_injective compositeMatrix) (he.symm.trans hF₀.symm))
  · intro he
    exact h₁ ((transform_injective compositeMatrix) (he.symm.trans hF₁.symm))

private theorem crossRatio_congr_fourth {X Y Z W W' : Point} (he : W = W')
    {h : FourDistinct X Y Z W} {h' : FourDistinct X Y Z W'} : crossRatio X Y Z W h = crossRatio X Y Z W' h' := by
  subst W'
  rfl

/-- Math Workspace anchor: h-fe2453c51bd56bd0. Each nonfixed point and its image form the
stated harmonic pair with the fixed points. -/
theorem harmonic_pair (P : Point) (h : transform compositeMatrix P ≠ P) :
    crossRatio (finite 0) (finite 1) P (transform compositeMatrix P) (harmonic_four_distinct P h) = -1 := by
  induction P using Projectivization.ind with
  | h w hw =>
    have h0 : w 0 ≠ 0 := fun he => h ((fixed_vector_iff w hw).mpr (Or.inl he))
    have h1 : w 1 ≠ w 0 := fun he => h ((fixed_vector_iff w hw).mpr (Or.inr he))
    have he := composite_mk w hw
    have hD : FourDistinct (finite 0) (finite 1) (Projectivization.mk ℝ w hw)
        (Projectivization.mk ℝ (compositeCoords w) (compositeCoords_ne hw)) := he ▸ harmonic_four_distinct _ h
    refine (crossRatio_congr_fourth he (h' := hD)).trans ?_
    change crossRatio (Projectivization.mk ℝ ![0, 1] (finiteRep_ne_zero 0))
      (Projectivization.mk ℝ ![1, 1] (finiteRep_ne_zero 1)) (Projectivization.mk ℝ w hw)
      (Projectivization.mk ℝ (compositeCoords w) (compositeCoords_ne hw)) hD = -1
    rw [crossRatio_mk]
    have hA : bracket ![0, 1] w = -w 0 := by simp [bracket]
    have hB : bracket ![1, 1] (compositeCoords w) = w 0 - w 1 := by
      simp [bracket, compositeCoords]
      ring
    have hC : bracket ![0, 1] (compositeCoords w) = -w 0 := by simp [bracket, compositeCoords]
    have hE : bracket ![1, 1] w = w 1 - w 0 := by simp [bracket]
    rw [crossRatioOfVectors, hA, hB, hC, hE]
    have hn : (-w 0) * (w 1 - w 0) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h0) (sub_ne_zero.mpr h1)
    apply (div_eq_iff hn).mpr
    ring

end

end MathLibrary.AffineProjectiveGeometry.PencilInvolutionExercise
