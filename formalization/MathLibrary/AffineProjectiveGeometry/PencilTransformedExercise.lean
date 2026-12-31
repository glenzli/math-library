import MathLibrary.AffineProjectiveGeometry.PencilSectionExample
import MathLibrary.AffineProjectiveGeometry.PencilVerticalExercise
import MathLibrary.AffineProjectiveGeometry.ProjectiveDualMotion

namespace MathLibrary.AffineProjectiveGeometry.PencilTransformedExercise

open Module ProjectivePlaneDuality ProjectiveCoordinateChanges ProjectiveIncidenceTables ProjectiveDualMotion
open PencilParameterSpaces
open PencilSectionExample (exampleCenter baseInfinity)
open PencilVerticalExercise (infinityLine)
open ProjectiveRankExamples (coordinateBasis coordinate_dimension)
open ProjectiveIncidenceTableExamples (coordinateLine mk_incident_coordinateLine_iff)
open scoped Matrix

noncomputable section

private abbrev PlaneCoords := Fin 3 → ℝ

attribute [local simp] Matrix.cons_val_two

private theorem row_ne_zero {v : PlaneCoords} (i : Fin 3) (h : v i ≠ 0) : v ≠ 0 :=
  fun he => h (congrFun he i)

/-- The original motion is represented by the matrix for `(x+z,y,x)`. -/
def exerciseMatrix : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  ⟨!![1, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 0, 1; 0, 1, 0; 1, 0, -1], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]⟩

/-- The actual linear equivalence corresponding to the stated projective motion. -/
def exerciseMotion : PlaneCoords ≃ₗ[ℝ] PlaneCoords := motion coordinateBasis exerciseMatrix

private theorem coordinates_self (v : PlaneCoords) : (coordinateBasis.repr v : PlaneCoords) = v := by
  funext i
  simp [coordinateBasis]

/-- The coordinate action is the one specified by the exercise. -/
theorem exerciseMotion_apply (v : PlaneCoords) : exerciseMotion v = ![v 0 + v 2, v 1, v 0] := by
  have he := motion_column coordinateBasis exerciseMatrix v
  simp only [coordinates_self] at he
  change exerciseMotion v = _ at he
  rw [he]
  funext i
  fin_cases i <;> simp [exerciseMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The old coordinates expressed in the new ones are `(Z,Y,X-Z)`. -/
theorem exerciseMotion_inverse (v : PlaneCoords) : exerciseMotion.symm v = ![v 2, v 1, v 0 - v 2] := by
  apply exerciseMotion.injective
  rw [LinearEquiv.apply_symm_apply, exerciseMotion_apply]
  funext i
  fin_cases i <;> simp

/-- The inverse transpose in the standard and dual bases is the stated matrix. -/
theorem dual_exercise_matrix : (exerciseMatrix⁻¹).val.transpose = !![0, 0, 1; 0, 1, 0; 1, 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Math Workspace anchor: h-4fc0290d794d4384. The stated matrix acts on the actual dual-basis
column of every covector. -/
theorem dual_exercise_column (f : Dual ℝ PlaneCoords) :
    (coordinateBasis.dualBasis.repr (exerciseMotion.symm.dualMap f) : PlaneCoords) =
      (!![0, 0, 1; 0, 1, 0; 1, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (coordinateBasis.dualBasis.repr f : PlaneCoords) := by
  rw [← dual_exercise_matrix]
  exact dual_motion_column coordinateBasis exerciseMatrix f

/-- The transported equation of `(a,b,d)` has new coefficients `(d,b,a-d)`. -/
theorem transported_equation (a b d : ℝ) :
    movedEquation exerciseMotion (functionalFromRow (![a, b, d] : PlaneCoords)) = functionalFromRow ![d, b, a - d] := by
  apply LinearMap.ext
  intro v
  change functionalFromRow (![a, b, d] : PlaneCoords) (exerciseMotion.symm v) = _
  rw [exerciseMotion_inverse, functionalFromRow_apply, functionalFromRow_apply]
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- The center of the transformed pencil is `[1:1:0]`. -/
def newCenter : Projectivization ℝ PlaneCoords :=
  Projectivization.mk ℝ ![1, 1, 0] (row_ne_zero 0 (by norm_num))

theorem exerciseCenter_image : projectivizeEquiv exerciseMotion exampleCenter = newCenter := by
  simp only [exampleCenter, newCenter, projectivizeEquiv_mk]
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  refine ⟨1, ?_⟩
  rw [one_smul, exerciseMotion_apply]
  funext i
  fin_cases i <;> norm_num

/-- The original equation is incident with the old center precisely when `b+d=0`. -/
theorem original_pencil_condition (a b d : ℝ) (h : (![a, b, d] : PlaneCoords) ≠ 0) :
    Incident exampleCenter (coordinateLine ![a, b, d] h) ↔ b + d = 0 := by
  simp [exampleCenter, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]

private theorem old_pencil_row_ne {a b : ℝ} (h : (a, b) ≠ (0 : ℝ × ℝ)) : (![a, b, -b] : PlaneCoords) ≠ 0 := by
  intro he
  exact h (Prod.ext (congrFun he 0) (congrFun he 1))

private theorem new_pencil_row_ne {a b : ℝ} (h : (a, b) ≠ (0 : ℝ × ℝ)) : (![-b, b, a + b] : PlaneCoords) ≠ 0 := by
  intro he
  have hb : b = 0 := congrFun he 1
  have ha : a + b = 0 := congrFun he 2
  have ha' : a = 0 := by linarith only [ha, hb]
  exact h (Prod.ext ha' hb)

/-- The old pencil parameter `(a,b)` represents `ax+b(y-z)=0`. -/
def originalMember (a b : ℝ) (h : (a, b) ≠ (0 : ℝ × ℝ)) : Line PlaneCoords :=
  coordinateLine ![a, b, -b] (old_pencil_row_ne h)

/-- The new member represents `b(Y-X)+(a+b)Z=0`. -/
def imageMember (a b : ℝ) (h : (a, b) ≠ (0 : ℝ × ℝ)) : Line PlaneCoords :=
  coordinateLine ![-b, b, a + b] (new_pencil_row_ne h)

/-- Transporting the actual old pencil member gives the stated new member. -/
theorem originalMember_image (a b : ℝ) (h : (a, b) ≠ (0 : ℝ × ℝ)) :
    lineMotion exerciseMotion (originalMember a b h) = imageMember a b h := by
  apply Subtype.ext
  change (functionalFromRow (![a, b, -b] : PlaneCoords)).ker.map exerciseMotion.toLinearMap =
    (functionalFromRow (![-b, b, a + b] : PlaneCoords)).ker
  rw [← movedEquation_ker, transported_equation, sub_neg_eq_add]

/-- The stated form comprises every nonzero equation through the new center. -/
theorem image_pencil_equations (a b d : ℝ) (h : (![a, b, d] : PlaneCoords) ≠ 0) :
    Incident newCenter (coordinateLine ![a, b, d] h) ↔
      ∃ s t : ℝ, (s, t) ≠ (0 : ℝ × ℝ) ∧ (![-t, t, s + t] : PlaneCoords) = ![a, b, d] := by
  have hc : Incident newCenter (coordinateLine ![a, b, d] h) ↔ a + b = 0 := by
    simp [newCenter, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]
  rw [hc]
  constructor
  · intro he
    have hrow : (![-b, b, (d - b) + b] : PlaneCoords) = ![a, b, d] := by
      funext i
      fin_cases i
      · change -b = a
        linarith only [he]
      · rfl
      · simp
    have hparam : (d - b, b) ≠ (0 : ℝ × ℝ) := by
      intro hz
      have hb : b = 0 := congrArg Prod.snd hz
      have hd : d - b = 0 := congrArg Prod.fst hz
      have ha : a = 0 := by linarith only [he, hb]
      have hd' : d = 0 := by linarith only [hd, hb]
      apply h
      rw [ha, hb, hd']
      funext i
      fin_cases i <;> rfl
    exact ⟨d - b, b, hparam, hrow⟩
  · rintro ⟨s, t, _, he⟩
    have h0 : -t = a := congrFun he 0
    have h1 : t = b := congrFun he 1
    linarith only [h0, h1]

/-- A transported pencil member is the target line at infinity exactly when `b=0`. -/
theorem imageMember_infinity_iff (a b : ℝ) (h : (a, b) ≠ (0 : ℝ × ℝ)) : imageMember a b h = infinityLine ↔ b = 0 := by
  constructor
  · intro he
    have hP : Incident baseInfinity infinityLine := by
      simp [baseInfinity, infinityLine, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]
    rw [← he] at hP
    simpa [baseInfinity, imageMember, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three] using hP
  · intro hb
    subst b
    have ha : a ≠ 0 := fun he => h (Prod.ext he rfl)
    apply Subtype.ext
    ext v
    change functionalFromRow (![-(0 : ℝ), 0, a + 0] : PlaneCoords) v = 0 ↔ functionalFromRow (![0, 0, 1] : PlaneCoords) v = 0
    simp [dotProduct, Fin.sum_univ_three, mul_eq_zero, ha]

/-- The source line `x=0` is the old member whose image is the target infinity. -/
def sourceHorizonMember : Line PlaneCoords := originalMember 1 0 (by simp)

/-- The source line belongs to the pencil and its image has equation `Z=0`. -/
theorem sourceHorizon_image : Incident exampleCenter sourceHorizonMember ∧ lineMotion exerciseMotion sourceHorizonMember = infinityLine := by
  constructor
  · exact (original_pencil_condition 1 0 (-0) (row_ne_zero 0 (by norm_num))).mpr (by norm_num)
  · rw [sourceHorizonMember, originalMember_image, imageMember_infinity_iff]

/-- No other source line can be mapped to the target line at infinity. -/
theorem sourceHorizon_unique (L : Line PlaneCoords) :
    lineMotion exerciseMotion L = infinityLine ↔ L = sourceHorizonMember := by
  constructor
  · intro he
    have hh := congrArg (dualPoint coordinate_dimension) (he.trans sourceHorizon_image.2.symm)
    rw [dual_motion_line, dual_motion_line] at hh
    apply (dualPointEquiv coordinate_dimension).injective
    exact (projectivizeEquiv (W := Dual ℝ PlaneCoords) (U := Dual ℝ PlaneCoords) exerciseMotion.symm.dualMap).injective hh
  · rintro rfl
    exact sourceHorizon_image.2

end

end MathLibrary.AffineProjectiveGeometry.PencilTransformedExercise
