import MathLibrary.AffineProjectiveGeometry.PencilCrossRatioCorrespondence
import MathLibrary.AffineProjectiveGeometry.ProjectiveRankExamples

namespace MathLibrary.AffineProjectiveGeometry.PencilVerticalExercise

open Module ProjectivePlaneDuality ProjectiveDualJoins ProjectiveIncidenceTables
open ProjectiveCoordinateChanges (equationRow evaluation_eq_dotProduct)
open ProjectiveIncidenceTableExamples (coordinateLine mk_incident_coordinateLine_iff)
open ProjectiveRankExamples (yAxisPoint coordinateBasis coordinate_dimension)
open ProjectiveDualTransversal (embedPoint embedPoint_incident lineCrossRatio)
open PencilParameterSpaces PencilCrossRatioDefinition
open ProjectiveCrossRatio (bracket bracket_eq_zero_iff crossRatioOfVectors)
open scoped Matrix

noncomputable section

private abbrev PlaneCoords := Fin 3 → ℝ
private abbrev RowCoords := Fin 2 → ℝ

attribute [local simp] Matrix.cons_val_two

private theorem column_ne_zero {v : PlaneCoords} (i : Fin 3) (h : v i ≠ 0) : v ≠ 0 :=
  fun he => h (congrFun he i)

private theorem coordinate_y : coordinateBasis 1 = (![0, 1, 0] : PlaneCoords) := by
  rw [Pi.basisFun_apply]
  funext i
  fin_cases i <;> norm_num [Pi.single_apply]

private theorem functional_row (f : Dual ℝ PlaneCoords) : functionalFromRow (equationRow coordinateBasis f) = f := by
  apply LinearMap.ext
  intro v
  rw [functionalFromRow_apply, evaluation_eq_dotProduct coordinateBasis f v]
  have h : (coordinateBasis.repr v : PlaneCoords) = v := by funext i; simp [coordinateBasis]
  rw [h]

/-- A nonzero equation belongs to the pencil at `[0:1:0]` exactly when its middle coefficient is zero. -/
theorem center_equation_iff (a b d : ℝ) (h : (![a, b, d] : PlaneCoords) ≠ 0) :
    Incident yAxisPoint (coordinateLine ![a, b, d] h) ↔ b = 0 := by
  simp [yAxisPoint, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]

/-- All actual lines of the pencil are given by the nonzero equations `ax+dz=0`. -/
theorem pencil_all_equations (L : Line PlaneCoords) : Incident yAxisPoint L ↔
    ∃ (a d : ℝ) (h : (![a, 0, d] : PlaneCoords) ≠ 0), L = coordinateLine ![a, 0, d] h := by
  constructor
  · intro hL
    let P := dualPoint coordinate_dimension L
    let f := P.rep
    have hEq : L.val = f.ker := (dualPoint_eq_mk_iff coordinate_dimension L f P.rep_nonzero).mp
      (Projectivization.mk_rep P).symm
    have hy : f (![0, 1, 0] : PlaneCoords) = 0 := by
      have h := hL
      rw [yAxisPoint, mk_incident_iff, hEq] at h
      exact h
    let a := equationRow coordinateBasis f 0
    let d := equationRow coordinateBasis f 2
    have he : equationRow coordinateBasis f = ![a, 0, d] := by
      funext i
      fin_cases i
      · rfl
      · change f (coordinateBasis 1) = 0
        rw [coordinate_y, hy]
      · rfl
    have hf : functionalFromRow (![a, 0, d] : PlaneCoords) = f := he ▸ functional_row f
    have hn : (![a, 0, d] : PlaneCoords) ≠ 0 := by
      intro hz
      apply P.rep_nonzero
      change f = 0
      rw [← hf, hz]
      ext v
      simp [functionalFromRow_apply]
    refine ⟨a, d, hn, Subtype.ext ?_⟩
    change L.val = (functionalFromRow (![a, 0, d] : PlaneCoords)).ker
    rw [hEq, hf]
  · rintro ⟨a, d, h, rfl⟩
    exact (center_equation_iff a 0 d h).mpr rfl

/-- The finite members have normalized equation `x=tz`. -/
def verticalLine (t : ℝ) : Line PlaneCoords := coordinateLine ![1, 0, -t] (column_ne_zero 0 (by norm_num))

/-- The remaining member is the line `z=0`. -/
def infinityLine : Line PlaneCoords := coordinateLine ![0, 0, 1] (column_ne_zero 2 (by norm_num))

private theorem kernel_row_scale (a : PlaneCoords) {r : ℝ} (hr : r ≠ 0) :
    (functionalFromRow (r • a)).ker = (functionalFromRow a).ker := by
  ext v
  simp [LinearMap.mem_ker, functionalFromRow_apply, smul_dotProduct, mul_eq_zero, hr]

/-- The pencil consists exactly of the vertical lines together with infinity. -/
theorem pencil_normalized (L : Line PlaneCoords) :
    Incident yAxisPoint L ↔ (∃ t : ℝ, L = verticalLine t) ∨ L = infinityLine := by
  rw [pencil_all_equations]
  constructor
  · rintro ⟨a, d, hn, rfl⟩
    by_cases ha : a = 0
    · subst a
      have hd : d ≠ 0 := by
        intro he
        apply hn
        rw [he]
        funext i
        fin_cases i <;> rfl
      right
      apply Subtype.ext
      change (functionalFromRow (![0, 0, d] : PlaneCoords)).ker = (functionalFromRow (![0, 0, 1] : PlaneCoords)).ker
      have hs : (![0, 0, d] : PlaneCoords) = d • ![0, 0, 1] := by
        funext i
        fin_cases i <;> simp [smul_eq_mul]
      rw [hs, kernel_row_scale _ hd]
    · left
      refine ⟨-d / a, Subtype.ext ?_⟩
      change (functionalFromRow (![a, 0, d] : PlaneCoords)).ker = (functionalFromRow (![1, 0, -(-d / a)] : PlaneCoords)).ker
      have hs : (![a, 0, d] : PlaneCoords) = a • ![1, 0, -(-d / a)] := by
        funext i
        fin_cases i <;> simp [smul_eq_mul, ha, mul_comm a]
      rw [hs, kernel_row_scale _ ha]
  · rintro (⟨t, rfl⟩ | rfl)
    · exact ⟨1, -t, column_ne_zero 0 (by norm_num), rfl⟩
    · exact ⟨0, 1, column_ne_zero 2 (by norm_num), rfl⟩

/-- The line used for the independent check is `x+y=z`. -/
def exerciseSection : Line PlaneCoords := coordinateLine ![1, 1, -1] (column_ne_zero 0 (by norm_num))

/-- This section avoids the center of the pencil. -/
theorem section_avoids_center : ¬ Incident yAxisPoint exerciseSection :=
  fun h => one_ne_zero ((center_equation_iff 1 1 (-1) (column_ne_zero 0 (by norm_num))).mp h)

/-- The stated finite intersection is `[t:1-t:1]`. -/
def finiteSectionPoint (t : ℝ) : Projectivization ℝ PlaneCoords :=
  Projectivization.mk ℝ ![t, 1 - t, 1] (column_ne_zero 2 (by norm_num))

/-- The line at infinity cuts the section at `[1:-1:0]`. -/
def infinitySectionPoint : Projectivization ℝ PlaneCoords :=
  Projectivization.mk ℝ ![1, -1, 0] (column_ne_zero 0 (by norm_num))

private theorem section_unique (M : Line PlaneCoords) (hM : Incident yAxisPoint M)
    (Q : Projectivization ℝ PlaneCoords) (hQ : Incident Q M ∧ Incident Q exerciseSection)
    (P : Projectivization ℝ PlaneCoords) : Incident P M ∧ Incident P exerciseSection ↔ P = Q := by
  have hn : M ≠ exerciseSection := fun he => section_avoids_center (he ▸ hM)
  obtain ⟨R, _, hu⟩ := exists_unique_intersection coordinate_dimension hn
  exact ⟨fun hP => (hu P hP).trans (hu Q hQ).symm, by rintro rfl; exact hQ⟩

/-- Each finite member has the claimed unique intersection. -/
theorem finite_section (t : ℝ) (P : Projectivization ℝ PlaneCoords) :
    Incident P (verticalLine t) ∧ Incident P exerciseSection ↔ P = finiteSectionPoint t := by
  apply section_unique (verticalLine t) ((pencil_normalized _).mpr (Or.inl ⟨t, rfl⟩)) (finiteSectionPoint t) _ P
  simp [finiteSectionPoint, verticalLine, exerciseSection, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]

/-- The infinity member has the claimed unique intersection. -/
theorem infinity_section (P : Projectivization ℝ PlaneCoords) :
    Incident P infinityLine ∧ Incident P exerciseSection ↔ P = infinitySectionPoint := by
  apply section_unique infinityLine ((pencil_normalized _).mpr (Or.inr rfl)) infinitySectionPoint _ P
  norm_num [infinitySectionPoint, infinityLine, exerciseSection, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]

/-- The two-dimensional coefficient space for the vertical pencil. -/
def verticalPencilSpace : Line (Dual ℝ PlaneCoords) := dualLine coordinate_dimension yAxisPoint

private def verticalRow (u : RowCoords) : PlaneCoords := ![u 0, 0, u 1]
private def cutColumn (u : RowCoords) : PlaneCoords := ![u 1 - u 0, u 0, u 1]

private def covectorMap : RowCoords →ₗ[ℝ] Dual ℝ PlaneCoords where
  toFun u := functionalFromRow (verticalRow u)
  map_add' u v := by
    apply LinearMap.ext
    intro w
    simp [verticalRow, dotProduct, Fin.sum_univ_three]
    ring
  map_smul' r u := by
    apply LinearMap.ext
    intro w
    simp [verticalRow, dotProduct, Fin.sum_univ_three, smul_eq_mul]
    ring

private def pencilLinear : RowCoords →ₗ[ℝ] verticalPencilSpace.val := covectorMap.codRestrict _ (fun u => by
  rw [verticalPencilSpace, yAxisPoint, dualLine_mk_ker_eval, LinearMap.mem_ker, Dual.eval_apply]
  change functionalFromRow (verticalRow u) (![0, 1, 0] : PlaneCoords) = 0
  simp [verticalRow, dotProduct, Fin.sum_univ_three])

private def cutAmbientLinear : RowCoords →ₗ[ℝ] PlaneCoords where
  toFun := cutColumn
  map_add' u v := by
    funext i
    fin_cases i
    · simp [cutColumn, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    · rfl
    · rfl
  map_smul' r v := by
    funext i
    fin_cases i <;> simp [cutColumn, smul_eq_mul, mul_sub]

private def cutLinear : RowCoords →ₗ[ℝ] exerciseSection.val :=
  cutAmbientLinear.codRestrict _ fun u => by
    change functionalFromRow (![1, 1, -1] : PlaneCoords) (cutColumn u) = 0
    simp [cutColumn, dotProduct, Fin.sum_univ_three]

private theorem cutLinear_value (u : RowCoords) : (cutLinear u).val = cutColumn u := rfl

private theorem row_dimension : finrank ℝ RowCoords = 2 := by norm_num [RowCoords, Module.finrank_pi]

/-- Coordinates `(a,d)` are actual covectors in the basis `x,z` of the vertical pencil. -/
def verticalPencilEquiv : RowCoords ≃ₗ[ℝ] verticalPencilSpace.val := by
  apply LinearEquiv.ofInjectiveOfFinrankEq (K := ℝ) (V := RowCoords) (V' := verticalPencilSpace.val) pencilLinear
  · intro u v he
    have h : functionalFromRow (verticalRow u) = functionalFromRow (verticalRow v) := congrArg Subtype.val he
    funext i
    fin_cases i
    · simpa [verticalRow, dotProduct, Fin.sum_univ_three] using congrArg (fun f : Dual ℝ PlaneCoords => f ![1, 0, 0]) h
    · simpa [verticalRow, dotProduct, Fin.sum_univ_three] using congrArg (fun f : Dual ℝ PlaneCoords => f ![0, 0, 1]) h
  · exact row_dimension.trans verticalPencilSpace.property.symm

/-- Coordinates `(y,z)` give actual points on the section line `x+y=z`. -/
def sectionParameterEquiv : RowCoords ≃ₗ[ℝ] exerciseSection.val := by
  apply LinearEquiv.ofInjectiveOfFinrankEq (K := ℝ) (V := RowCoords) (V' := exerciseSection.val) cutLinear
  · intro u v he
    have h : cutColumn u = cutColumn v := by simpa only [cutLinear_value] using congrArg Subtype.val he
    funext i
    fin_cases i
    · exact congrFun h 1
    · exact congrFun h 2
  · exact row_dimension.trans exerciseSection.property.symm

/-- The underlying covector given by pencil coordinates is the equation `ax+dz`. -/
theorem verticalPencilEquiv_apply (u : RowCoords) : (verticalPencilEquiv u).val = functionalFromRow (verticalRow u) := by
  change ((verticalPencilEquiv.toLinearMap u).val) = _
  rw [verticalPencilEquiv, LinearEquiv.coe_ofInjectiveOfFinrankEq]
  rfl

/-- The underlying section representative at coordinates `(y,z)` is `(z-y,y,z)`. -/
theorem sectionParameterEquiv_apply (u : RowCoords) : (sectionParameterEquiv u).val = cutColumn u := by
  change ((sectionParameterEquiv.toLinearMap u).val) = _
  rw [sectionParameterEquiv, LinearEquiv.coe_ofInjectiveOfFinrankEq]
  exact cutLinear_value u

/-- The four requested covector pairs in their stated order. -/
def exercisePencilReps : Fin 4 → RowCoords := ![![1, 1], ![1, 0], ![1, -2], ![0, 1]]

/-- The four independently computed section pairs in their stated order. -/
def exerciseSectionReps : Fin 4 → RowCoords := ![![2, 1], ![1, 1], ![-1, 1], ![-1, 0]]

private theorem exercise_brackets (i j : Fin 4) (h : i ≠ j) :
    bracket (exercisePencilReps i) (exercisePencilReps j) ≠ 0 ∧
      bracket (exerciseSectionReps i) (exerciseSectionReps j) ≠ 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [exercisePencilReps, exerciseSectionReps, ProjectiveCrossRatio.bracket, Matrix.cons_val_succ, Fin.ext_iff] at *

private theorem reps_nonzero (v : Fin 4 → RowCoords) (h : ∀ i j, i ≠ j → bracket (v i) (v j) ≠ 0) (i : Fin 4) : v i ≠ 0 := by
  intro he
  have hi : i ≠ i + 1 := by fin_cases i <;> decide
  exact h i (i + 1) hi (by simp [he, ProjectiveCrossRatio.bracket])

private theorem pencilRep_ne (i : Fin 4) : exercisePencilReps i ≠ 0 :=
  reps_nonzero exercisePencilReps (fun j k h => (exercise_brackets j k h).1) i

private theorem sectionRep_ne (i : Fin 4) : exerciseSectionReps i ≠ 0 :=
  reps_nonzero exerciseSectionReps (fun j k h => (exercise_brackets j k h).2) i

private def pointFamily {W : Type*} [AddCommGroup W] [Module ℝ W] (e : RowCoords ≃ₗ[ℝ] W)
    (v : Fin 4 → RowCoords) (hv : ∀ i, v i ≠ 0) (i : Fin 4) : Projectivization ℝ W :=
  Projectivization.mk ℝ (e (v i)) (e.map_ne_zero_iff.mpr (hv i))

private theorem pointFamily_injective {W : Type*} [AddCommGroup W] [Module ℝ W] (e : RowCoords ≃ₗ[ℝ] W)
    (v : Fin 4 → RowCoords) (hv : ∀ i, v i ≠ 0) (hd : ∀ i j, i ≠ j → bracket (v i) (v j) ≠ 0) :
    Function.Injective (pointFamily e v hv) := by
  intro i j he
  by_contra hn
  have h : Projectivization.mk ℝ (v i) (hv i) = Projectivization.mk ℝ (v j) (hv j) :=
    Projectivization.map_injective e.toLinearMap e.injective he
  exact hd i j hn ((bracket_eq_zero_iff (hv i) (hv j)).mpr h)

private theorem pointFamily_crossRatio {W : Type*} [AddCommGroup W] [Module ℝ W] (e : RowCoords ≃ₗ[ℝ] W)
    (v : Fin 4 → RowCoords) (hv : ∀ i, v i ≠ 0) (hi : Function.Injective (pointFamily e v hv)) :
    lineCrossRatio (Basis.ofEquivFun e.symm) (pointFamily e v hv) hi = crossRatioOfVectors (v 0) (v 1) (v 2) (v 3) := by
  have h := lineCrossRatio_representatives (Basis.ofEquivFun e.symm) (fun i => e (v i)) (fun i => e.map_ne_zero_iff.mpr (hv i)) hi
  simpa only [pointFamily, lineBracket, Basis.equivFun_ofEquivFun, LinearEquiv.symm_apply_apply, crossRatioOfVectors] using h

/-- The four actual coefficient classes in the full vertical pencil. -/
def chosenCoefficientPoints : Fin 4 → Projectivization ℝ verticalPencilSpace.val :=
  @pointFamily verticalPencilSpace.val inferInstance inferInstance verticalPencilEquiv exercisePencilReps pencilRep_ne

/-- The four actual points in the section line. -/
def chosenSectionPoints : Fin 4 → Projectivization ℝ exerciseSection.val :=
  pointFamily sectionParameterEquiv exerciseSectionReps sectionRep_ne

/-- The four original lines have the order `-1,0,2,∞`. -/
def chosenLines : Fin 4 → Line PlaneCoords := ![verticalLine (-1), verticalLine 0, verticalLine 2, infinityLine]

/-- The corresponding intersections in the same order. -/
def chosenAmbientSection : Fin 4 → Projectivization ℝ PlaneCoords :=
  ![finiteSectionPoint (-1), finiteSectionPoint 0, finiteSectionPoint 2, infinitySectionPoint]

/-- The four given covector classes are the actual dual points of the four chosen pencil lines. -/
theorem chosenCoefficientPoints_match (i : Fin 4) :
    embedPoint verticalPencilSpace (chosenCoefficientPoints i) = dualPoint coordinate_dimension (chosenLines i) := by
  rw [chosenCoefficientPoints, pointFamily, embedPoint, Projectivization.map_mk]
  symm
  apply (dualPoint_eq_mk_iff _ _ _ _).mpr
  change (chosenLines i).val = ((verticalPencilEquiv (exercisePencilReps i)).val).ker
  rw [verticalPencilEquiv_apply]
  fin_cases i <;> norm_num [chosenLines, verticalLine, infinityLine, coordinateLine, functionalLine, verticalRow,
    exercisePencilReps, Matrix.cons_val_succ]

/-- The four computed section parameters give precisely the stated projective intersections. -/
theorem chosenSectionPoints_match (i : Fin 4) :
    embedPoint exerciseSection (chosenSectionPoints i) = chosenAmbientSection i := by
  rw [chosenSectionPoints, pointFamily, embedPoint, Projectivization.map_mk]
  have he : exerciseSection.val.subtype (sectionParameterEquiv (exerciseSectionReps i)) = cutColumn (exerciseSectionReps i) :=
    sectionParameterEquiv_apply (exerciseSectionReps i)
  fin_cases i <;> simp only [chosenAmbientSection, finiteSectionPoint, infinitySectionPoint] <;>
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr <;> refine ⟨1, ?_⟩ <;>
    rw [one_smul, he] <;> funext j <;> fin_cases j <;>
    norm_num [exerciseSectionReps, cutColumn, Matrix.cons_val_succ]

/-- The independent section construction produces the unique intersection of each chosen line. -/
theorem chosen_section_unique (i : Fin 4) (P : Projectivization ℝ PlaneCoords) :
    Incident P (chosenLines i) ∧ Incident P exerciseSection ↔ P = embedPoint exerciseSection (chosenSectionPoints i) := by
  rw [chosenSectionPoints_match]
  fin_cases i
  · exact finite_section (-1) P
  · exact finite_section 0 P
  · exact finite_section 2 P
  · exact infinity_section P

/-- The four pencil coefficients define distinct projective points. -/
theorem chosenCoefficientPoints_injective : Function.Injective chosenCoefficientPoints :=
  @pointFamily_injective verticalPencilSpace.val inferInstance inferInstance verticalPencilEquiv exercisePencilReps pencilRep_ne
    (fun i j h => (exercise_brackets i j h).1)

/-- The four resulting section points are distinct. -/
theorem chosenSectionPoints_injective : Function.Injective chosenSectionPoints :=
  pointFamily_injective sectionParameterEquiv exerciseSectionReps sectionRep_ne (fun i j h => (exercise_brackets i j h).2)

/-- Math Workspace anchor: h-dd33aaf28c2ff940. The independent pencil and section calculations
both give exactly `3/2`. -/
theorem exercise_cross_ratios :
    lineCrossRatio (Basis.ofEquivFun verticalPencilEquiv.symm) chosenCoefficientPoints chosenCoefficientPoints_injective = 3 / 2 ∧
      lineCrossRatio (Basis.ofEquivFun sectionParameterEquiv.symm) chosenSectionPoints chosenSectionPoints_injective = 3 / 2 := by
  have hP := @pointFamily_crossRatio verticalPencilSpace.val inferInstance inferInstance verticalPencilEquiv
    exercisePencilReps pencilRep_ne chosenCoefficientPoints_injective
  have hS := pointFamily_crossRatio (W := exerciseSection.val) sectionParameterEquiv exerciseSectionReps
    sectionRep_ne chosenSectionPoints_injective
  refine ⟨hP.trans ?_, hS.trans ?_⟩
  · change crossRatioOfVectors ![1, 1] ![1, 0] ![1, -2] ![0, 1] = 3 / 2
    norm_num [crossRatioOfVectors, ProjectiveCrossRatio.bracket]
  · change crossRatioOfVectors ![2, 1] ![1, 1] ![-1, 1] ![-1, 0] = 3 / 2
    norm_num [crossRatioOfVectors, ProjectiveCrossRatio.bracket]

end

end MathLibrary.AffineProjectiveGeometry.PencilVerticalExercise
