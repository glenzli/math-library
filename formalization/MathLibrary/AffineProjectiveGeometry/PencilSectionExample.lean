import MathLibrary.AffineProjectiveGeometry.PencilCenterCounterexample
import MathLibrary.AffineProjectiveGeometry.PencilCrossRatioCorrespondence

namespace MathLibrary.AffineProjectiveGeometry.PencilSectionExample

open Module ProjectivePlaneDuality ProjectiveDualJoins ProjectiveIncidenceTables
open ProjectiveDualTransversal PencilParameterSpaces PencilCrossRatioDefinition
open PencilCenterCounterexample (baseLine basePoint basePoint_incident)
open ProjectiveIncidenceTableExamples (coordinateLine mk_incident_coordinateLine_iff)
open ProjectiveCrossRatio (bracket bracket_eq_zero_iff crossRatioOfVectors)
open scoped Matrix

noncomputable section

private abbrev PlaneCoords := Fin 3 → ℝ
private abbrev RowCoords := Fin 2 → ℝ

attribute [local simp] Matrix.cons_val_two

private theorem column_ne_zero {v : PlaneCoords} (i : Fin 3) (h : v i ≠ 0) : v ≠ 0 :=
  fun he => h (congrFun he i)

private theorem plane_dimension : finrank ℝ PlaneCoords = 3 := by norm_num [PlaneCoords, Module.finrank_pi]
private theorem row_dimension : finrank ℝ RowCoords = 2 := by norm_num [RowCoords, Module.finrank_pi]

/-- The stated pencil center is `[0:1:1]`. -/
def exampleCenter : Projectivization ℝ PlaneCoords :=
  Projectivization.mk ℝ ![0, 1, 1] (column_ne_zero 1 (by norm_num))

/-- The new section of the pencil is the line `x=z`. -/
def targetLine : Line PlaneCoords := coordinateLine ![1, 0, -1] (column_ne_zero 0 (by norm_num))

/-- Neither the old base line nor the new section contains the center. -/
theorem center_avoids_lines : ¬ Incident exampleCenter baseLine ∧ ¬ Incident exampleCenter targetLine := by
  norm_num [exampleCenter, baseLine, targetLine, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]

/-- The line through the center and `[t:0:1]` has equation `x+t(y-z)=0`. -/
def finiteJoin (t : ℝ) : Line PlaneCoords := coordinateLine ![1, t, -t] (column_ne_zero 0 (by norm_num))

/-- The fourth join has equation `y=z`. -/
def infinityJoin : Line PlaneCoords := coordinateLine ![0, 1, -1] (column_ne_zero 1 (by norm_num))

/-- The fourth base point is `[1:0:0]`. -/
def baseInfinity : Projectivization ℝ PlaneCoords :=
  Projectivization.mk ℝ ![1, 0, 0] (column_ne_zero 0 (by norm_num))

/-- The finite equation is the unique join for every finite parameter. -/
theorem finiteJoin_unique (t : ℝ) (L : Line PlaneCoords) :
    Incident exampleCenter L ∧ Incident (basePoint t) L ↔ L = finiteJoin t := by
  have hne : exampleCenter ≠ basePoint t := by
    intro he
    exact center_avoids_lines.1 (he.symm ▸ basePoint_incident t)
  have h : Incident exampleCenter (finiteJoin t) ∧ Incident (basePoint t) (finiteJoin t) := by
    simp [exampleCenter, basePoint, finiteJoin, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]
  obtain ⟨M, _, hu⟩ := exists_unique_joinLine hne
  exact ⟨fun hL => (hu L hL).trans (hu (finiteJoin t) h).symm, by rintro rfl; exact h⟩

/-- The infinity equation is the unique join of the center and the fourth base point. -/
theorem infinityJoin_unique (L : Line PlaneCoords) :
    Incident exampleCenter L ∧ Incident baseInfinity L ↔ L = infinityJoin := by
  have hb : Incident baseInfinity baseLine := by
    simp [baseInfinity, baseLine, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]
  have hne : exampleCenter ≠ baseInfinity := fun he => center_avoids_lines.1 (he.symm ▸ hb)
  have h : Incident exampleCenter infinityJoin ∧ Incident baseInfinity infinityJoin := by
    simp [exampleCenter, baseInfinity, infinityJoin, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]
  obtain ⟨M, _, hu⟩ := exists_unique_joinLine hne
  exact ⟨fun hL => (hu L hL).trans (hu infinityJoin h).symm, by rintro rfl; exact h⟩

/-- In section coordinates `(y,z)`, the equation of the finite join is `ty+(1-t)z=0`. -/
theorem finite_section_equation (t : ℝ) {v : PlaneCoords} (hv : v ≠ 0) :
    Incident (Projectivization.mk ℝ v hv) targetLine ∧ Incident (Projectivization.mk ℝ v hv) (finiteJoin t) ↔
      v 0 = v 2 ∧ t * v 1 + (1 - t) * v 2 = 0 := by
  simp [targetLine, finiteJoin, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]
  constructor
  · rintro ⟨he, hf⟩
    have hx : v 0 = v 2 := by linarith only [he]
    rw [hx] at hf
    exact ⟨hx, by linarith only [hf]⟩
  · rintro ⟨hx, hf⟩
    rw [hx]
    exact ⟨by ring, by linarith only [hf]⟩

/-- The projectivized coefficient space of the example's pencil. -/
def pencilSpace : Line (Dual ℝ PlaneCoords) := dualLine plane_dimension exampleCenter

private def baseAmbient (v : RowCoords) : PlaneCoords := ![v 0, 0, v 1]
private def sectionAmbient (v : RowCoords) : PlaneCoords := ![v 1, v 0, v 1]
private def pencilRow (v : RowCoords) : PlaneCoords := ![v 0, v 1, -v 1]

private def baseLinear : RowCoords →ₗ[ℝ] baseLine.val :=
  (LinearMap.pi (![LinearMap.proj 0, 0, LinearMap.proj 1] : Fin 3 → RowCoords →ₗ[ℝ] ℝ)).codRestrict _ (fun v => by
    change functionalFromRow (![0, 1, 0] : PlaneCoords) (baseAmbient v) = 0
    simp [baseAmbient, dotProduct, Fin.sum_univ_three])

private def sectionLinear : RowCoords →ₗ[ℝ] targetLine.val :=
  (LinearMap.pi (![LinearMap.proj 1, LinearMap.proj 0, LinearMap.proj 1] : Fin 3 → RowCoords →ₗ[ℝ] ℝ)).codRestrict _ (fun v => by
    change functionalFromRow (![1, 0, -1] : PlaneCoords) (sectionAmbient v) = 0
    simp [sectionAmbient, dotProduct, Fin.sum_univ_three])

private theorem baseLinear_value (v : RowCoords) : (baseLinear v).val = baseAmbient v := by
  funext i
  fin_cases i <;> simp [baseLinear, baseAmbient]

private theorem sectionLinear_value (v : RowCoords) : (sectionLinear v).val = sectionAmbient v := by
  funext i
  fin_cases i <;> simp [sectionLinear, sectionAmbient]

private def pencilAmbientLinear : RowCoords →ₗ[ℝ] Dual ℝ PlaneCoords where
  toFun v := functionalFromRow (pencilRow v)
  map_add' u v := by
    ext w
    simp [pencilRow, functionalFromRow_apply, dotProduct, Fin.sum_univ_three]
    ring
  map_smul' r v := by
    ext w
    simp [pencilRow, functionalFromRow_apply, dotProduct, Fin.sum_univ_three, smul_eq_mul]
    ring

private def pencilLinear : RowCoords →ₗ[ℝ] pencilSpace.val :=
  pencilAmbientLinear.codRestrict _ fun v => by
    rw [pencilSpace, exampleCenter, dualLine_mk_ker_eval, LinearMap.mem_ker, Dual.eval_apply]
    change functionalFromRow (pencilRow v) (![0, 1, 1] : PlaneCoords) = 0
    simp [pencilRow, dotProduct, Fin.sum_univ_three]

/-- The old line has coordinates `(x,z)`. -/
def baseParameterEquiv : RowCoords ≃ₗ[ℝ] baseLine.val := by
  apply LinearEquiv.ofInjectiveOfFinrankEq (K := ℝ) (V := RowCoords) (V' := baseLine.val) baseLinear
  · intro u v h
    have he : baseAmbient u = baseAmbient v := by simpa only [baseLinear_value] using congrArg Subtype.val h
    funext i
    fin_cases i
    · exact congrFun he 0
    · exact congrFun he 2
  · exact row_dimension.trans baseLine.property.symm

/-- The new section has coordinates `(y,z)`. -/
def targetParameterEquiv : RowCoords ≃ₗ[ℝ] targetLine.val := by
  apply LinearEquiv.ofInjectiveOfFinrankEq (K := ℝ) (V := RowCoords) (V' := targetLine.val) sectionLinear
  · intro u v h
    have he : sectionAmbient u = sectionAmbient v := by simpa only [sectionLinear_value] using congrArg Subtype.val h
    funext i
    fin_cases i
    · exact congrFun he 1
    · exact congrFun he 2
  · exact row_dimension.trans targetLine.property.symm

/-- The coefficient space of the pencil has basis `x` and `y-z`. -/
def pencilParameterEquiv : RowCoords ≃ₗ[ℝ] pencilSpace.val := by
  apply LinearEquiv.ofInjectiveOfFinrankEq (K := ℝ) (V := RowCoords) (V' := pencilSpace.val) pencilLinear
  · intro u v h
    have he : functionalFromRow (pencilRow u) = functionalFromRow (pencilRow v) := congrArg Subtype.val h
    funext i
    fin_cases i
    · have h0 := congrArg (fun f : Dual ℝ PlaneCoords => f ![1, 0, 0]) he
      simpa [pencilRow, dotProduct, Fin.sum_univ_three] using h0
    · have h1 := congrArg (fun f : Dual ℝ PlaneCoords => f ![0, 1, 0]) he
      simpa [pencilRow, dotProduct, Fin.sum_univ_three] using h1
  · exact row_dimension.trans pencilSpace.property.symm

/-- The base coordinates lift to the actual vector with `y=0`. -/
theorem baseParameter_value (v : RowCoords) : (baseParameterEquiv v).val = baseAmbient v := by
  change (((baseParameterEquiv).toLinearMap v).val) = _
  rw [baseParameterEquiv, LinearEquiv.coe_ofInjectiveOfFinrankEq]
  exact baseLinear_value v

/-- The section coordinates lift to the actual vector with `x=z`. -/
theorem targetParameter_value (v : RowCoords) : (targetParameterEquiv v).val = sectionAmbient v := by
  change (((targetParameterEquiv).toLinearMap v).val) = _
  rw [targetParameterEquiv, LinearEquiv.coe_ofInjectiveOfFinrankEq]
  exact sectionLinear_value v

/-- The two pencil coefficients give the actual functional `a*x+b*(y-z)`. -/
theorem pencilParameter_value (v : RowCoords) : (pencilParameterEquiv v).val = functionalFromRow (pencilRow v) := by
  change (((pencilParameterEquiv).toLinearMap v).val) = _
  rw [pencilParameterEquiv, LinearEquiv.coe_ofInjectiveOfFinrankEq]
  rfl

/-- The four base coordinates in the order `0,1,2,∞`. -/
def baseReps : Fin 4 → RowCoords := ![![0, 1], ![1, 1], ![2, 1], ![1, 0]]

/-- The four coefficients in the pencil basis `x,y-z`. -/
def pencilReps : Fin 4 → RowCoords := ![![1, 0], ![1, 1], ![1, 2], ![0, 1]]

/-- The four resulting intersections in the section coordinates `(y,z)`. -/
def targetReps : Fin 4 → RowCoords := ![![1, 0], ![0, 1], ![1, 2], ![1, 1]]

private theorem pairs_ne_zero (r : Fin 4 → RowCoords) (i : Fin 4)
    (h : ∀ j k, j ≠ k → bracket (r j) (r k) ≠ 0) : r i ≠ 0 := by
  intro he
  have hi : i ≠ i + 1 := by fin_cases i <;> decide
  exact h i (i + 1) hi (by simp [he, ProjectiveCrossRatio.bracket])

private theorem example_brackets (i j : Fin 4) (h : i ≠ j) :
    bracket (baseReps i) (baseReps j) ≠ 0 ∧ bracket (pencilReps i) (pencilReps j) ≠ 0 ∧
      bracket (targetReps i) (targetReps j) ≠ 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [baseReps, pencilReps, targetReps, ProjectiveCrossRatio.bracket, Matrix.cons_val_succ, Fin.ext_iff] at *

private theorem baseRep_ne (i : Fin 4) : baseReps i ≠ 0 :=
  pairs_ne_zero baseReps i fun j k h => (example_brackets j k h).1

private theorem pencilRep_ne (i : Fin 4) : pencilReps i ≠ 0 :=
  pairs_ne_zero pencilReps i fun j k h => (example_brackets j k h).2.1

private theorem targetRep_ne (i : Fin 4) : targetReps i ≠ 0 :=
  pairs_ne_zero targetReps i fun j k h => (example_brackets j k h).2.2

private def actualPoints {W : Type*} [AddCommGroup W] [Module ℝ W] (e : RowCoords ≃ₗ[ℝ] W)
    (r : Fin 4 → RowCoords) (hr : ∀ i, r i ≠ 0) (i : Fin 4) : Projectivization ℝ W :=
  Projectivization.mk ℝ (e (r i)) (e.map_ne_zero_iff.mpr (hr i))

private theorem actualPoints_injective {W : Type*} [AddCommGroup W] [Module ℝ W] (e : RowCoords ≃ₗ[ℝ] W)
    (r : Fin 4 → RowCoords) (hr : ∀ i, r i ≠ 0) (hd : ∀ i j, i ≠ j → bracket (r i) (r j) ≠ 0) :
    Function.Injective (actualPoints e r hr) := by
  intro i j hij
  by_contra hn
  have he : Projectivization.mk ℝ (r i) (hr i) = Projectivization.mk ℝ (r j) (hr j) :=
    Projectivization.map_injective e.toLinearMap e.injective hij
  exact hd i j hn ((bracket_eq_zero_iff (hr i) (hr j)).mpr he)

private theorem actualPoints_crossRatio {W : Type*} [AddCommGroup W] [Module ℝ W]
    (e : RowCoords ≃ₗ[ℝ] W) (r : Fin 4 → RowCoords) (hr : ∀ i, r i ≠ 0)
    (hi : Function.Injective (actualPoints e r hr)) :
    lineCrossRatio (Basis.ofEquivFun e.symm) (actualPoints e r hr) hi = crossRatioOfVectors (r 0) (r 1) (r 2) (r 3) := by
  have h := lineCrossRatio_representatives (Basis.ofEquivFun e.symm) (fun i => e (r i))
    (fun i => e.map_ne_zero_iff.mpr (hr i)) hi
  simpa only [actualPoints, lineBracket, Basis.equivFun_ofEquivFun, LinearEquiv.symm_apply_apply, crossRatioOfVectors] using h

/-- The four actual points of the base line. -/
def exampleBasePoints : Fin 4 → Projectivization ℝ baseLine.val := actualPoints baseParameterEquiv baseReps baseRep_ne

/-- The four actual coefficient classes of lines in the pencil. -/
def exampleCoefficientPoints : Fin 4 → Projectivization ℝ pencilSpace.val :=
  actualPoints pencilParameterEquiv pencilReps pencilRep_ne

/-- The four actual points of the section line. -/
def exampleTargetPoints : Fin 4 → Projectivization ℝ targetLine.val :=
  actualPoints targetParameterEquiv targetReps targetRep_ne

/-- The pencil lines obtained from the given coefficient classes. -/
def examplePencilLines (i : Fin 4) : PencilAt exampleCenter := (pencilParameters plane_dimension exampleCenter).symm
  (exampleCoefficientPoints i)

private theorem pencilRow_ne {v : RowCoords} (h : v ≠ 0) : pencilRow v ≠ 0 := by
  intro he
  apply h
  funext i
  fin_cases i
  · exact congrFun he 0
  · exact congrFun he 1

private theorem pencilLine_value (i : Fin 4) :
    (examplePencilLines i).val = coordinateLine (pencilRow (pencilReps i)) (pencilRow_ne (pencilRep_ne i)) := by
  apply (dualPointEquiv plane_dimension).injective
  change dualPoint plane_dimension (examplePencilLines i).val = dualPoint plane_dimension _
  rw [← pencilParameters_embed plane_dimension exampleCenter (examplePencilLines i)]
  have hP : pencilParameters plane_dimension exampleCenter (examplePencilLines i) = exampleCoefficientPoints i :=
    (pencilParameters plane_dimension exampleCenter).apply_symm_apply _
  rw [hP, (dualPoint_eq_mk_iff _ _ _ (functionalFromRow_ne_zero (pencilRow_ne (pencilRep_ne i)))).mpr rfl]
  simp only [exampleCoefficientPoints, actualPoints, embedPoint]
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  exact ⟨1, by rw [one_smul]; exact (pencilParameter_value (pencilReps i)).symm⟩

/-- Each of the four stated pencil lines contains the corresponding points of both bases. -/
theorem example_incidences (i : Fin 4) :
    Incident (embedPoint baseLine (exampleBasePoints i)) (examplePencilLines i).val ∧
      Incident (embedPoint targetLine (exampleTargetPoints i)) (examplePencilLines i).val := by
  rw [pencilLine_value]
  simp only [exampleBasePoints, exampleTargetPoints, actualPoints, embedPoint, Projectivization.map_mk,
    mk_incident_coordinateLine_iff]
  change pencilRow (pencilReps i) ⬝ᵥ (baseParameterEquiv (baseReps i)).val = 0 ∧
    pencilRow (pencilReps i) ⬝ᵥ (targetParameterEquiv (targetReps i)).val = 0
  rw [baseParameter_value, targetParameter_value]
  fin_cases i <;>
    norm_num [baseReps, pencilReps, targetReps, baseAmbient, sectionAmbient, pencilRow, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_succ]

/-- Each displayed point of the section is in fact its unique intersection with the corresponding member. -/
theorem example_unique_sections (i : Fin 4) (P : Projectivization ℝ PlaneCoords) :
    Incident P (examplePencilLines i).val ∧ Incident P targetLine ↔ P = embedPoint targetLine (exampleTargetPoints i) := by
  have hne : (examplePencilLines i).val ≠ targetLine := fun he => center_avoids_lines.2 (he ▸ (examplePencilLines i).property)
  have hQ := And.intro (example_incidences i).2 (embedPoint_incident targetLine (exampleTargetPoints i))
  obtain ⟨Q, _, hu⟩ := exists_unique_intersection plane_dimension hne
  exact ⟨fun hP => (hu P hP).trans (hu _ hQ).symm, by rintro rfl; exact hQ⟩

/-- The original zero moves to infinity, and the original infinity gets a finite coordinate. -/
theorem example_infinity_exchange :
    baseAmbient (baseReps 0) 2 ≠ 0 ∧ sectionAmbient (targetReps 0) 2 = 0 ∧
      baseAmbient (baseReps 3) 2 = 0 ∧ sectionAmbient (targetReps 3) 2 ≠ 0 := by
  change (1 : ℝ) ≠ 0 ∧ (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ (1 : ℝ) ≠ 0
  norm_num

/-- The four listed base points are distinct. -/
theorem exampleBase_injective : Function.Injective exampleBasePoints :=
  actualPoints_injective _ _ _ fun i j h => (example_brackets i j h).1

/-- The four listed pencil coefficient classes are distinct. -/
theorem exampleCoefficients_injective : Function.Injective exampleCoefficientPoints :=
  actualPoints_injective _ _ _ fun i j h => (example_brackets i j h).2.1

/-- The four listed points of the new section are distinct. -/
theorem exampleTarget_injective : Function.Injective exampleTargetPoints :=
  actualPoints_injective _ _ _ fun i j h => (example_brackets i j h).2.2

set_option backward.isDefEq.respectTransparency false in
/-- Math Workspace anchor: h-e08599389b72e4cb. The three cross ratios computed in the original line,
pencil, and new line all equal two. -/
theorem example_cross_ratios :
    lineCrossRatio (Basis.ofEquivFun baseParameterEquiv.symm) exampleBasePoints exampleBase_injective = 2 ∧
      lineCrossRatio (Basis.ofEquivFun pencilParameterEquiv.symm) exampleCoefficientPoints exampleCoefficients_injective = 2 ∧
      lineCrossRatio (Basis.ofEquivFun targetParameterEquiv.symm) exampleTargetPoints exampleTarget_injective = 2 := by
  have hb := actualPoints_crossRatio (W := baseLine.val) baseParameterEquiv baseReps baseRep_ne exampleBase_injective
  have hP : Function.Injective (@actualPoints pencilSpace.val inferInstance inferInstance pencilParameterEquiv pencilReps pencilRep_ne) :=
    exampleCoefficients_injective
  have hp := @actualPoints_crossRatio pencilSpace.val inferInstance inferInstance pencilParameterEquiv pencilReps pencilRep_ne hP
  have ht := actualPoints_crossRatio (W := targetLine.val) targetParameterEquiv targetReps targetRep_ne exampleTarget_injective
  refine ⟨hb.trans ?_, hp.trans ?_, ht.trans ?_⟩
  · change crossRatioOfVectors ![0, 1] ![1, 1] ![2, 1] ![1, 0] = 2
    norm_num [crossRatioOfVectors, ProjectiveCrossRatio.bracket]
  · change crossRatioOfVectors ![1, 0] ![1, 1] ![1, 2] ![0, 1] = 2
    norm_num [crossRatioOfVectors, ProjectiveCrossRatio.bracket]
  · change crossRatioOfVectors ![1, 0] ![0, 1] ![1, 2] ![1, 1] = 2
    norm_num [crossRatioOfVectors, ProjectiveCrossRatio.bracket]

end

end MathLibrary.AffineProjectiveGeometry.PencilSectionExample
