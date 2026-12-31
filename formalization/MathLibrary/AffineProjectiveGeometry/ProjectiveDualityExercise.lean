import MathLibrary.AffineProjectiveGeometry.ProjectiveDualJoins
import MathLibrary.AffineProjectiveGeometry.ProjectiveExamples

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveDualityExercise

open Module ProjectivePlaneDuality ProjectiveDualJoins ProjectiveLineEquations
open AffineLinesAndPlanes (Space3)
open ProjectiveIncidence (chartPoint chartVector homogeneous_finrank)
open ProjectiveExamples (exampleJoinLine examplePoints_ne example_join)

noncomputable section

private theorem vector_ne_zero_of_first {v : Space3} (h : v.1 ≠ 0) : v ≠ 0 :=
  fun he => h (congrArg (fun w : Space3 => w.1) he)

private theorem normalForm_nonzero {a : Space3} (ha : a ≠ 0) : normalForm a ≠ 0 := by
  intro h
  have hdim := normalForm_ker_finrank ha
  rw [h, LinearMap.ker_zero, finrank_top, homogeneous_finrank] at hdim
  omega

/-- A nonzero coefficient triple represents the point of the dual plane given by its linear functional. -/
def coefficientPoint (a : Space3) (ha : a ≠ 0) : Projectivization ℝ (Dual ℝ Space3) :=
  Projectivization.mk ℝ (normalForm a) (normalForm_nonzero ha)

private theorem coefficientPoint_incident_dual_mk {a v : Space3} (ha : a ≠ 0) (hv : v ≠ 0) :
    Incident (coefficientPoint a ha) (dualLine homogeneous_finrank (Projectivization.mk ℝ v hv)) ↔ normalForm a v = 0 := by
  rw [coefficientPoint, mk_incident_iff, dualLine_mk_ker_eval, LinearMap.mem_ker, Dual.eval_apply]

/-- The first dual line has equation `α + γ = 0`. -/
theorem first_dual_equation (a : Space3) (ha : a ≠ 0) :
    Incident (coefficientPoint a ha) (dualLine homogeneous_finrank (chartPoint 1 0)) ↔ a.1 + a.2.2 = 0 := by
  rw [chartPoint, coefficientPoint_incident_dual_mk]
  simp [chartVector]

/-- The second dual line has equation `2β + γ = 0`. -/
theorem second_dual_equation (a : Space3) (ha : a ≠ 0) :
    Incident (coefficientPoint a ha) (dualLine homogeneous_finrank (chartPoint 0 2)) ↔ 2 * a.2.1 + a.2.2 = 0 := by
  rw [chartPoint, coefficientPoint_incident_dual_mk]
  simp [chartVector, mul_comm]

/-- The nonzero common coefficient solutions are exactly the nonzero multiples of `(2,1,-2)`. -/
theorem dual_equations_solutions (a : Space3) (ha : a ≠ 0) :
    (a.1 + a.2.2 = 0 ∧ 2 * a.2.1 + a.2.2 = 0) ↔ ∃ k : ℝ, k ≠ 0 ∧ a = k • ((2, 1, -2) : Space3) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hb : a.2.1 ≠ 0 := by
      intro h
      have hz : a.2.2 = 0 := by linarith only [h₂, h]
      have hx : a.1 = 0 := by linarith only [h₁, hz]
      apply ha
      exact Prod.ext hx (Prod.ext h hz)
    refine ⟨a.2.1, hb, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change a.1 = a.2.1 * 2
      linarith
    · change a.2.1 = a.2.1 * 1
      rw [mul_one]
    · change a.2.2 = a.2.1 * (-2)
      linarith
  · rintro ⟨k, _, rfl⟩
    constructor
    · change k * 2 + k * (-2) = 0
      ring
    · change 2 * (k * 1) + k * (-2) = 0
      ring

/-- The line `L` is the one computed in example 2.7. -/
abbrev firstLine : Line Space3 := exampleJoinLine

/-- The line `M` has equation `2x+y+z=0`. -/
def secondLine : Line Space3 := equationLine (2, 1, 1) (vector_ne_zero_of_first (by norm_num))

/-- In dual coordinates, the point represented by `L` is `[2:1:-2]`. -/
theorem firstLine_dual : dualPoint homogeneous_finrank firstLine =
    coefficientPoint (2, 1, -2) (vector_ne_zero_of_first (by norm_num)) :=
  (dualPoint_eq_mk_iff homogeneous_finrank _ _ _).mpr rfl

/-- In dual coordinates, the point represented by `M` is `[2:1:1]`. -/
theorem secondLine_dual : dualPoint homogeneous_finrank secondLine =
    coefficientPoint (2, 1, 1) (vector_ne_zero_of_first (by norm_num)) :=
  (dualPoint_eq_mk_iff homogeneous_finrank _ _ _).mpr rfl

/-- The two specified dual lines meet at `Lᵛ`. -/
theorem dual_lines_intersection :
    ((dualLine homogeneous_finrank (chartPoint 1 0)).val.projectivization : Set (Projectivization ℝ (Dual ℝ Space3))) ∩
      (dualLine homogeneous_finrank (chartPoint 0 2)).val.projectivization = {dualPoint homogeneous_finrank firstLine} := by
  have h : joinLine (chartPoint 1 0) (chartPoint 0 2) examplePoints_ne = firstLine := example_join
  rw [← h]
  exact dualLines_inter_eq_singleton homogeneous_finrank examplePoints_ne

private theorem firstLine_ne_secondLine : firstLine ≠ secondLine := by
  intro h
  unfold firstLine exampleJoinLine secondLine at h
  obtain ⟨k, _, hk⟩ := (equationLine_eq_iff _ _).mp h
  have hx := congrArg (fun v : Space3 => v.1) hk
  have hz := congrArg (fun v : Space3 => v.2.2) hk
  change (2 : ℝ) = k * 2 at hx
  change (-2 : ℝ) = k * 1 at hz
  linarith only [hx, hz]

/-- The common point of the two primal lines, represented by `[1:-2:0]`. -/
def commonPoint : Projectivization ℝ Space3 :=
  Projectivization.mk ℝ (1, -2, 0) (vector_ne_zero_of_first (by norm_num))

private theorem commonPoint_incident : Incident commonPoint firstLine ∧ Incident commonPoint secondLine := by
  constructor
  · change normalForm (2, 1, -2) (1, -2, 0) = 0
    norm_num
  · change normalForm (2, 1, 1) (1, -2, 0) = 0
    norm_num

/-- The only common point of the two original lines is `[1:-2:0]`. -/
theorem commonPoint_iff (R : Projectivization ℝ Space3) : Incident R firstLine ∧ Incident R secondLine ↔ R = commonPoint := by
  constructor
  · induction R using Projectivization.ind with
    | h v hv =>
      rintro ⟨hL, hM⟩
      have h₁ : 2 * v.1 + 1 * v.2.1 + (-2) * v.2.2 = 0 := (mk_incident_iff hv firstLine).mp hL
      have h₂ : 2 * v.1 + 1 * v.2.1 + 1 * v.2.2 = 0 := (mk_incident_iff hv secondLine).mp hM
      have hz : v.2.2 = 0 := by linarith only [h₁, h₂]
      have hy : v.2.1 = -2 * v.1 := by linarith only [h₁, hz]
      unfold commonPoint
      apply (Projectivization.mk_eq_mk_iff' ℝ _ _ hv _).mpr
      refine ⟨v.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · change v.1 * 1 = v.1
        rw [mul_one]
      · change v.1 * (-2) = v.2.1
        linarith only [hy]
      · change v.1 * 0 = v.2.2
        simp [hz]
  · rintro rfl
    exact commonPoint_incident

/-- The dual line of the common point has equation `α - 2β = 0`. -/
theorem commonPoint_dual_equation (a : Space3) (ha : a ≠ 0) :
    Incident (coefficientPoint a ha) (dualLine homogeneous_finrank commonPoint) ↔ a.1 - 2 * a.2.1 = 0 := by
  rw [commonPoint, coefficientPoint_incident_dual_mk]
  simp [sub_eq_add_neg, mul_comm]

/-- Math Workspace anchor: h-5e1db1d2a444116b. The dual line of the computed meet joins the two dual points. -/
theorem commonPoint_dual_join : dualLine homogeneous_finrank commonPoint =
    joinLine (dualPoint homogeneous_finrank firstLine) (dualPoint homogeneous_finrank secondLine)
      (dualPoints_ne homogeneous_finrank firstLine_ne_secondLine) :=
  (incidents_iff_dual_join homogeneous_finrank firstLine_ne_secondLine commonPoint).mp commonPoint_incident

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveDualityExercise
