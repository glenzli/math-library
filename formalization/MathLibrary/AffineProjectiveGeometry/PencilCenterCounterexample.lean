import MathLibrary.AffineProjectiveGeometry.ProjectiveIncidenceTableExamples
import MathLibrary.AffineProjectiveGeometry.ProjectiveDualJoins

namespace MathLibrary.AffineProjectiveGeometry.PencilCenterCounterexample

open Module ProjectivePlaneDuality ProjectiveDualJoins ProjectiveIncidenceTableExamples
open scoped Matrix

noncomputable section

attribute [local simp] Matrix.cons_val_two

private theorem column_ne_zero {v : Coordinates} (i : Fin 3) (h : v i ≠ 0) : v ≠ 0 :=
  fun he => h (congrFun he i)

/-- The base line in the example is `y=0`. -/
def baseLine : Line Coordinates := coordinateLine ![0, 1, 0] (column_ne_zero 1 (by norm_num))

/-- The points on the base line in the affine chart `z=1`. -/
def basePoint (x : ℝ) : Projectivization ℝ Coordinates :=
  Projectivization.mk ℝ ![x, 0, 1] (column_ne_zero 2 (by norm_num))

/-- Distinct values of `x` give distinct projective points on the base line. -/
theorem basePoint_injective : Function.Injective basePoint := by
  intro x y h
  simp only [basePoint, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨r, hr⟩ := h
  have hr₁ : r = 1 := by simpa using congrFun hr 2
  simpa [hr₁] using (congrFun hr 0).symm

/-- All the displayed points lie on `y=0`. -/
theorem basePoint_incident (x : ℝ) : Incident (basePoint x) baseLine := by
  simp [basePoint, baseLine, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]

/-- The chosen center `[0:0:1]` is on this particular base line. -/
theorem center_incident : Incident commonAxisPoint baseLine := basePoint_incident 0

/-- The join of the center with any other displayed point is the base line itself. -/
theorem collapsed_join (x : ℝ) (hx : x ≠ 0) (M : Line Coordinates) :
    Incident commonAxisPoint M ∧ Incident (basePoint x) M ↔ M = baseLine := by
  have hne : commonAxisPoint ≠ basePoint x := fun he => hx (basePoint_injective he).symm
  have hBase := And.intro center_incident (basePoint_incident x)
  obtain ⟨T, _, hu⟩ := exists_unique_joinLine hne
  exact ⟨fun h => (hu M h).trans (hu baseLine hBase).symm, by rintro rfl; exact hBase⟩

/-- Math Workspace anchor: h-d51e3998d677cb30. The two stated different points give the same center join. -/
theorem stated_points_collapse : basePoint 1 ≠ basePoint 2 ∧
    (∀ M : Line Coordinates, Incident commonAxisPoint M ∧ Incident (basePoint 1) M ↔ M = baseLine) ∧
    (∀ M : Line Coordinates, Incident commonAxisPoint M ∧ Incident (basePoint 2) M ↔ M = baseLine) :=
  ⟨basePoint_injective.ne (by norm_num), collapsed_join 1 (by norm_num), collapsed_join 2 (by norm_num)⟩

/-- At the center itself, at least two distinct lines are possible. -/
theorem center_no_unique_join : ¬ ∃! M : Line Coordinates, Incident commonAxisPoint M ∧ Incident commonAxisPoint M := by
  let N := coordinateLine (![1, 0, 0] : Coordinates) (column_ne_zero 0 (by norm_num))
  have hN : Incident commonAxisPoint N := by
    simp [N, commonAxisPoint, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]
  have hNe : N ≠ baseLine := by
    intro he
    have h := basePoint_incident 1
    rw [← he] at h
    simp [N, basePoint, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three] at h
  rintro ⟨M, _, hu⟩
  exact hNe ((hu N ⟨hN, hN⟩).trans (hu baseLine ⟨center_incident, center_incident⟩).symm)

/-- Intersecting the base line with itself gives the entire base line. -/
theorem coincident_section (P : Projectivization ℝ Coordinates) :
    Incident P baseLine ∧ Incident P baseLine ↔ Incident P baseLine := ⟨And.left, fun h => ⟨h, h⟩⟩

/-- Every other pencil member has only the center as its intersection with the base line. -/
theorem distinct_section (M : Line Coordinates) (hM : Incident commonAxisPoint M) (hne : M ≠ baseLine)
    (P : Projectivization ℝ Coordinates) : Incident P M ∧ Incident P baseLine ↔ P = commonAxisPoint := by
  have hd : finrank ℝ Coordinates = 3 := by norm_num [Coordinates, Module.finrank_pi]
  obtain ⟨Q, _, hu⟩ := exists_unique_intersection hd hne
  have hC := And.intro hM center_incident
  exact ⟨fun h => (hu P h).trans (hu commonAxisPoint hC).symm, by rintro rfl; exact hC⟩

end

end MathLibrary.AffineProjectiveGeometry.PencilCenterCounterexample
