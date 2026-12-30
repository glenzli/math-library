import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SeparationExamples

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem two_constraints_feasible {a : Fin 3 → Plane} {b : Fin 3 → ℝ}
    (h : ∀ j, ∃ x : Plane, ∀ i ≠ j, ⟪a i, x⟫ ≤ b i) :
    ∀ s : Finset (Fin 3), s.card ≤ 2 → ∃ x : Plane, ∀ i ∈ s, ⟪a i, x⟫ ≤ b i := by
  intro s hs
  have hex : ∃ j : Fin 3, j ∉ s := by
    by_contra! hall
    have heq : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [heq] at hs
    norm_num at hs
  obtain ⟨j, hj⟩ := hex
  obtain ⟨x, hx⟩ := h j
  exact ⟨x, fun i hi => hx i (fun heq => hj (heq ▸ hi))⟩

/--
The normals ordered as the textbook's three constraints for example 6.8.
Math Workspace anchor: h-19fdcc4321aa3102
-/
def farkasExampleNormals : Fin 3 → Plane := ![planePoint (-1) 0, planePoint 0 (-1), planePoint 1 1]

/--
The levels of the three inequalities in their at-most form.
Math Workspace anchor: h-19fdcc4321aa3102
-/
def farkasExampleLevels : Fin 3 → ℝ := ![-1, -1, 1]

/--
The three literal inequalities are infeasible and the all-one multiplier is a normalized certificate.
Every two inequalities in the family are feasible.
Math Workspace anchor: h-19fdcc4321aa3102
-/
theorem farkasExample_certificate :
    (∑ i, (1 : ℝ) • farkasExampleNormals i) = 0 ∧
      (∑ i, (1 : ℝ) * farkasExampleLevels i) = -1 ∧
      (¬ ∃ x : Plane, ∀ i, ⟪farkasExampleNormals i, x⟫ ≤ farkasExampleLevels i) ∧
      ∀ s : Finset (Fin 3), s.card ≤ 2 → ∃ x : Plane, ∀ i ∈ s, ⟪farkasExampleNormals i, x⟫ ≤ farkasExampleLevels i := by
  refine ⟨?_, ?_, ?_, two_constraints_feasible ?_⟩
  · apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ, farkasExampleNormals, planePoint]
  · norm_num [Fin.sum_univ_succ, farkasExampleLevels]
  · rintro ⟨x, hx⟩
    have h₀ : -(x 0) ≤ -1 := by
      simpa [farkasExampleNormals, farkasExampleLevels, inner_plane_coordinates] using hx 0
    have h₁ : -(x 1) ≤ -1 := by
      simpa [farkasExampleNormals, farkasExampleLevels, inner_plane_coordinates] using hx 1
    have h₂ : x 0 + x 1 ≤ 1 := by
      have h := hx (2 : Fin 3)
      change ⟪planePoint 1 1, x⟫ ≤ 1 at h
      simpa [inner_plane_coordinates] using h
    linarith
  · intro j
    let z : Fin 3 → Plane := ![planePoint 0 1, planePoint 1 0, planePoint 1 1]
    refine ⟨z j, ?_⟩
    intro i hi
    fin_cases j <;> fin_cases i <;>
      first | exact (hi rfl).elim |
        norm_num [z, farkasExampleNormals, farkasExampleLevels, inner_planePoint]

/--
The normals for the exercise system x ≥ 2, y ≥ 1, 2x + y ≤ 4.
Math Workspace anchor: h-dceece961937faca
-/
def farkasExerciseNormals : Fin 3 → Plane := ![planePoint (-1) 0, planePoint 0 (-1), planePoint 2 1]

/--
The corresponding levels in the textbook's order.
Math Workspace anchor: h-dceece961937faca
-/
def farkasExerciseLevels : Fin 3 → ℝ := ![-2, -1, 4]

/--
The exercise system has exactly one normalized nonnegative multiplier, (2,1,1).
Math Workspace anchor: h-dceece961937faca
-/
theorem farkasExercise_unique_certificate (coeff : Fin 3 → ℝ) :
    (∀ i, 0 ≤ coeff i) ∧ (∑ i, coeff i • farkasExerciseNormals i) = 0 ∧
      (∑ i, coeff i * farkasExerciseLevels i) = -1 ↔ coeff = ![2, 1, 1] := by
  constructor
  · rintro ⟨_, hn, hb⟩
    have h₀ := congrArg (fun x : Plane => x 0) hn
    have h₁ := congrArg (fun x : Plane => x 1) hn
    norm_num [Fin.sum_univ_succ, farkasExerciseNormals, planePoint] at h₀ h₁
    norm_num [Fin.sum_univ_succ, farkasExerciseLevels] at hb
    funext i
    fin_cases i <;> simp <;> linarith only [h₀, h₁, hb]
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · apply PiLp.ext
      intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ, farkasExerciseNormals, planePoint]
    · norm_num [Fin.sum_univ_succ, farkasExerciseLevels]

/--
The three deletion witnesses in the paired solution prove feasibility for any two constraints.
Math Workspace anchor: h-dceece961937faca
-/
theorem farkasExercise_each_two :
    (∀ s : Finset (Fin 3), s.card ≤ 2 →
      ∃ x : Plane, ∀ i ∈ s, ⟪farkasExerciseNormals i, x⟫ ≤ farkasExerciseLevels i) := by
  apply two_constraints_feasible
  intro j
  let z : Fin 3 → Plane := ![planePoint 0 1, planePoint 2 0, planePoint 2 1]
  refine ⟨z j, ?_⟩
  intro i hi
  fin_cases j <;> fin_cases i <;>
    first | exact (hi rfl).elim |
      norm_num [z, farkasExerciseNormals, farkasExerciseLevels, inner_planePoint]

/--
On the literal empty feasible set x₁ ≤ 0, -x₁ ≤ -1, the inequality x₂ ≤ 0 is valid
and there is no multiplier representation of its normal.
Math Workspace anchor: h-71641796c64faf08
-/
theorem empty_feasible_set_no_multipliers :
    let a : Fin 2 → Plane := ![planePoint 1 0, planePoint (-1) 0]
    let b : Fin 2 → ℝ := ![0, -1]
    let c := planePoint 0 1
    (¬ ∃ x : Plane, ∀ i, ⟪a i, x⟫ ≤ b i) ∧
      (∀ x : Plane, (∀ i, ⟪a i, x⟫ ≤ b i) → ⟪c, x⟫ ≤ 0) ∧
      ¬ ∃ coeff : Fin 2 → ℝ, (∀ i, 0 ≤ coeff i) ∧ (∑ i, coeff i • a i) = c ∧ (∑ i, coeff i * b i) ≤ 0 := by
  let a : Fin 2 → Plane := ![planePoint 1 0, planePoint (-1) 0]
  let b : Fin 2 → ℝ := ![0, -1]
  let c := planePoint 0 1
  have hempty : ¬ ∃ x : Plane, ∀ i, ⟪a i, x⟫ ≤ b i := by
    rintro ⟨x, hx⟩
    have h₀ : x 0 ≤ 0 := by simpa [a, b, inner_plane_coordinates] using hx 0
    have h₁ : -(x 0) ≤ -1 := by simpa [a, b, inner_plane_coordinates] using hx 1
    linarith
  refine ⟨hempty, fun x hx => (hempty ⟨x, hx⟩).elim, ?_⟩
  rintro ⟨coeff, _, hnormal, _⟩
  have h₂ := congrArg (fun x : Plane => x 1) hnormal
  norm_num [Fin.sum_univ_succ, a, c, planePoint] at h₂

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
