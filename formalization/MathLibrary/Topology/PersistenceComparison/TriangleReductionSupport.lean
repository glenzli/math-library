import MathLibrary.Topology.PersistenceStability.RealFilteredHomology
import MathLibrary.Topology.RipsStages.TotalBoundary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Coefficients, cancellations and intervals for small simplicial boundaries
-/

open Matrix CategoryTheory

namespace MathLibrary.Topology.Persistence.BoundaryIntervals.TriangleExamples

open RipsStages SimplicialPrism Stability

variable {F : Type*} [Field F] {n : ℕ}

noncomputable section

private theorem coefficient_of_word (i : FaceLabel (Fin 3)) (xs : List (Fin 3)) :
    totalCoefficient i (totalRead (word xs)) = if xs = i.val then 1 else 0 := by
  classical
  unfold totalRead word
  rw [FreeAbelianGroup.lift_apply_of]
  by_cases valid : xs ≠ [] ∧ xs.Pairwise (· < ·)
  · rw [dif_pos valid, totalCoefficient, FreeAbelianGroup.lift_apply_of]
    have same : (⟨xs, valid⟩ : FaceLabel (Fin 3)) = i ↔ xs = i.val := Subtype.ext_iff
    simp only [same]
  · have other : xs ≠ i.val := fun equal => valid (equal.symm ▸ i.property)
    rw [dif_neg valid, map_zero, if_neg other]

/-- Read a signed boundary entry by alternating over the actual deleted faces.

Math Workspace anchor: h-02d6ebe1796c525b -/
theorem face_coefficient (i j : FaceLabel (Fin 3)) :
    totalIntegralMatrix i j =
      alternating ((faceWords j.val).map (fun xs => if xs = i.val then (1 : ℤ) else 0)) := by
  rw [totalIntegralMatrix_entry, totalBoundary, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    totalInclude_of, boundary_word, boundaryOn_alternating, ← alternating_map totalRead,
    ← alternating_map (totalCoefficient i)]
  simp only [List.map_map, Function.comp_def, coefficient_of_word]

/-- A cancellation has multiplier one when the two actual leading coefficients agree. -/
theorem cancel_equal_pivots {D P R : Matrix (Fin n) (Fin n) F} {j k p : Fin n} {last : ℕ}
    (ordered : last ≤ j.val) (earlier : k < j)
    (target : LeadingAt (fun i => R i j) p) (source : LeadingAt (fun i => R i k) p)
    (same : R p j = R p k) (trace : ColumnReductionTrace D last P R) :
    ColumnReductionTrace D j.val (subtract_column P j k 1) (subtract_column R j k 1) := by
  have factor : R p j / R p k = 1 := by rw [same, div_self source.1]
  simpa only [factor] using ColumnReductionTrace.cancel ordered earlier target source trace

/-- A table of pivots with checked leading rows and checked zero columns is exact. -/
theorem pivot_table_iff {R : Matrix (Fin n) (Fin n) F} {pivot : Fin n → Option (Fin n)}
    (leading : ∀ j p, pivot j = some p → LeadingAt (fun i => R i j) p)
    (vanishes : ∀ j, pivot j = none → ∀ i, R i j = 0) (j p : Fin n) :
    LeadingAt (fun i => R i j) p ↔ pivot j = some p := by
  refine ⟨?_, leading j p⟩
  intro actual
  cases eq : pivot j with
  | none => exact (actual.1 (vanishes j eq p)).elim
  | some q => rw [leadingAt_unique (leading j q eq) actual]

theorem zero_column_iff_pivot_none {R : Matrix (Fin n) (Fin n) F} {pivot : Fin n → Option (Fin n)}
    (checked : ∀ j p, LeadingAt (fun i => R i j) p ↔ pivot j = some p) (j : Fin n) :
    (fun i => R i j) = 0 ↔ pivot j = none := by
  constructor
  · intro zero
    cases eq : pivot j with
    | none => rfl
    | some p => exact (((checked j p).2 eq).1 (congrFun zero p)).elim
  · intro none
    by_contra nonzero
    obtain ⟨p, leading⟩ := exists_leadingAt nonzero
    have some_p := (checked j p).1 leading
    rw [none] at some_p
    contradiction

theorem real_death_at_pivot {C : FilteredBoundary F n} (output : C.Reduction)
    (f : Fin n → ℝ) {k : ℕ} (i : output.Births k) {j : Fin n}
    (pivot : LeadingAt (fun r => output.reduction.reduced r j) i.val) :
    realDeath output f k i = (f j : WithTop ℝ) := by
  classical
  have paired : ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val := ⟨j, pivot⟩
  unfold realDeath
  rw [dif_pos paired, output.distinct (Classical.choose_spec paired) pivot]

theorem real_death_at_unpaired {C : FilteredBoundary F n} (output : C.Reduction)
    (f : Fin n → ℝ) {k : ℕ} (i : output.Births k)
    (unpaired : ∀ j, ¬ LeadingAt (fun r => output.reduction.reduced r j) i.val) :
    realDeath output f k i = ⊤ := by
  classical
  unfold realDeath
  exact dif_neg (fun ⟨j, paired⟩ => unpaired j paired)

theorem monotone_real_grades (C : FilteredBoundary F n) : Monotone (fun i => (C.grade i : ℝ)) := by
  intro i j ordered
  change (C.grade i : ℝ) ≤ (C.grade j : ℝ)
  exact_mod_cast C.monotone_grade ordered

/-- Use the audited interval decomposition with the concrete deaths verified in the example.
The source is ordinary homology of the actual real-parameter chain diagram.

Math Workspace anchor: h-02d6ebe1796c525b -/
def homology_intervals_of_deaths {C : FilteredBoundary F n} (output : C.Reduction) (k : ℕ)
    (death : Fin n → WithTop ℝ)
    (correct : ∀ i : output.Births k, realDeath output (fun j => (C.grade j : ℝ)) k i = death i.val) :
    realFilteredHomology C (fun j => (C.grade j : ℝ)) (monotone_real_grades C) k ≅
      realIntervalDiagram F (fun i : output.Births k => (C.grade i.val : ℝ)) (fun i => death i.val) := by
  rw [← funext correct]
  exact realFilteredBarcodeIso output _ (monotone_real_grades C) k

end

end MathLibrary.Topology.Persistence.BoundaryIntervals.TriangleExamples
