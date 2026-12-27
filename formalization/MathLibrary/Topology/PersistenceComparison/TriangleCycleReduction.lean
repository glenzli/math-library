import MathLibrary.Topology.PersistenceComparison.TriangleReductionSupport

/-!
# Reduction of the filtered boundary of an unfilled triangle
-/

open Matrix CategoryTheory

namespace MathLibrary.Topology.Persistence.BoundaryIntervals.TriangleExamples

open RipsStages SimplicialPrism Stability

noncomputable section

variable (F : Type*) [Field F]

/-- The three vertices, then the three oriented edges in order 12, 02, 01. -/
def triangleCycleFaces : Fin 6 → FaceLabel (Fin 3) :=
  ![⟨[0], by decide⟩, ⟨[1], by decide⟩, ⟨[2], by decide⟩,
    ⟨[1, 2], by decide⟩, ⟨[0, 2], by decide⟩, ⟨[0, 1], by decide⟩]

private def cycle_matrix (K : Type*) [Ring K] : Matrix (Fin 6) (Fin 6) K :=
  !![0, 0, 0,  0, -1, -1;
     0, 0, 0, -1,  0,  1;
     0, 0, 0,  1,  1,  0;
     0, 0, 0,  0,  0,  0;
     0, 0, 0,  0,  0,  0;
     0, 0, 0,  0,  0,  0]

def triangleCycleGrades : Fin 6 → ℕ := ![0, 1, 2, 3, 4, 6]

private def cycle_degrees : Fin 6 → ℕ := ![0, 0, 0, 1, 1, 1]

/-- The ordered filtered chain boundary of the cycle, with no two-simplex. -/
def triangleCycleBoundary : FilteredBoundary F 6 where
  boundary := cycle_matrix F
  degree := cycle_degrees
  grade := triangleCycleGrades
  square_zero := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, cycle_matrix]
  boundary_degree := by
    intro i j nonzero
    fin_cases i <;> fin_cases j <;> norm_num [cycle_matrix] at nonzero <;> decide
  boundary_upper := by
    intro i j earlier
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.le_def] at earlier <;> simp [cycle_matrix]
  monotone_grade := by
    intro i j earlier
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.le_def, triangleCycleGrades] at *

/-- Each entry is the signed simplicial boundary coefficient of the named faces.

Math Workspace anchor: h-07a269375c2c4dc9 -/
theorem triangleCycle_boundary_entry (i j : Fin 6) :
    (triangleCycleBoundary F).boundary i j =
      (totalIntegralMatrix (triangleCycleFaces i) (triangleCycleFaces j) : F) := by
  change cycle_matrix F i j = _
  rw [face_coefficient]
  fin_cases i <;> fin_cases j <;>
    norm_num [cycle_matrix, triangleCycleFaces, faceWords, alternating, Fin.ext_iff] <;> decide

theorem triangleCycle_boundary_degree (i : Fin 6) :
    (triangleCycleBoundary F).degree i = (triangleCycleFaces i).degree := by
  change cycle_degrees i = _
  fin_cases i <;> decide

/-- After the first subtraction, the middle edge has the boundary of edge 01. -/
def triangleCycleMiddleMatrix : Matrix (Fin 6) (Fin 6) F :=
  !![0, 0, 0,  0, -1, -1;
     0, 0, 0, -1,  1,  1;
     0, 0, 0,  1,  0,  0;
     0, 0, 0,  0,  0,  0;
     0, 0, 0,  0,  0,  0;
     0, 0, 0,  0,  0,  0]

def triangleCycleReducedMatrix : Matrix (Fin 6) (Fin 6) F :=
  !![0, 0, 0,  0, -1, 0;
     0, 0, 0, -1,  1, 0;
     0, 0, 0,  1,  0, 0;
     0, 0, 0,  0,  0, 0;
     0, 0, 0,  0,  0, 0;
     0, 0, 0,  0,  0, 0]

private def cycle_basis : Matrix (Fin 6) (Fin 6) F :=
  !![1, 0, 0, 0,  0,  0;
     0, 1, 0, 0,  0,  0;
     0, 0, 1, 0,  0,  0;
     0, 0, 0, 1, -1,  1;
     0, 0, 0, 0,  1, -1;
     0, 0, 0, 0,  0,  1]

private theorem cycle_first_pivots :
    LeadingAt (fun i => cycle_matrix F i 3) 2 ∧ LeadingAt (fun i => cycle_matrix F i 4) 2 := by
  constructor
  all_goals
    refine ⟨by simp [cycle_matrix], ?_⟩
    intro i later
    fin_cases i <;> norm_num [Fin.lt_def] at later <;> simp [cycle_matrix]

private theorem cycle_second_pivots :
    LeadingAt (fun i => triangleCycleMiddleMatrix F i 4) 1 ∧
      LeadingAt (fun i => triangleCycleMiddleMatrix F i 5) 1 := by
  constructor
  all_goals
    refine ⟨by simp [triangleCycleMiddleMatrix], ?_⟩
    intro i later
    fin_cases i <;> norm_num [Fin.lt_def] at later <;> simp [triangleCycleMiddleMatrix]

/-- Math Workspace anchor: h-07a269375c2c4dc9 -/
theorem triangleCycle_first_subtraction :
    subtract_column (triangleCycleBoundary F).boundary 4 3 1 = triangleCycleMiddleMatrix F := by
  ext i j
  change subtract_column (cycle_matrix F) 4 3 1 i j = _
  fin_cases i <;> fin_cases j <;>
    norm_num [subtract_column, Matrix.updateCol_apply, Fin.ext_iff, cycle_matrix, triangleCycleMiddleMatrix]
  all_goals
    first
    | change (-1 : F) - 0 = -1; simp
    | change (0 : F) - (-1) = 1; simp
    | change (1 : F) - 1 = 0; simp
    | change (0 : F) - 0 = 0; simp

/-- Math Workspace anchor: h-07a269375c2c4dc9 -/
theorem triangleCycle_second_subtraction :
    subtract_column (triangleCycleMiddleMatrix F) 5 4 1 = triangleCycleReducedMatrix F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [subtract_column, Matrix.updateCol_apply, Fin.ext_iff, triangleCycleMiddleMatrix,
      triangleCycleReducedMatrix]
  all_goals
    first
    | change (-1 : F) - (-1) = 0; simp
    | change (1 : F) - 1 = 0; simp
    | change (0 : F) - 0 = 0; simp

private theorem cycle_basis_subtractions :
    subtract_column (subtract_column (1 : Matrix (Fin 6) (Fin 6) F) 4 3 1) 5 4 1 = cycle_basis F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [subtract_column, Matrix.updateCol_apply, Matrix.one_apply, Fin.ext_iff, cycle_basis]

/-- Both targets start nonzero. The first subtraction leaves the new pivot
in row 1, and the second makes the last edge column zero.

Math Workspace anchor: h-07a269375c2c4dc9 -/
theorem triangleCycle_changes_both_columns :
    (fun i => (triangleCycleBoundary F).boundary i 4) ≠ (fun i => triangleCycleMiddleMatrix F i 4) ∧
      (fun i => triangleCycleMiddleMatrix F i 4) ≠ 0 ∧
      (fun i => triangleCycleMiddleMatrix F i 5) ≠ 0 ∧
      (fun i => triangleCycleReducedMatrix F i 5) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro eq
    have entries := congrFun eq 2
    change cycle_matrix F 2 4 = triangleCycleMiddleMatrix F 2 4 at entries
    exact one_ne_zero entries
  · exact fun eq => (cycle_second_pivots F).1.1 (congrFun eq 1)
  · exact fun eq => (cycle_second_pivots F).2.1 (congrFun eq 1)
  · funext i
    fin_cases i <;> simp [triangleCycleReducedMatrix]

private theorem cycle_trace :
    ColumnReductionTrace (triangleCycleBoundary F).boundary 5 (cycle_basis F) (triangleCycleReducedMatrix F) := by
  have first := cancel_equal_pivots (j := 4) (k := 3) (p := 2) (by decide) (by decide)
    (cycle_first_pivots F).2 (cycle_first_pivots F).1 rfl ColumnReductionTrace.start
  change ColumnReductionTrace (triangleCycleBoundary F).boundary 4
    (subtract_column 1 4 3 1) (subtract_column (triangleCycleBoundary F).boundary 4 3 1) at first
  rw [triangleCycle_first_subtraction] at first
  have second := cancel_equal_pivots (j := 5) (k := 4) (p := 1) (by decide) (by decide)
    (cycle_second_pivots F).2 (cycle_second_pivots F).1 rfl first
  simpa only [triangleCycle_second_subtraction, cycle_basis_subtractions] using second

/-- The only pivot pairs are vertex 2 with edge 12 and vertex 1 with edge 02. -/
def triangleCyclePivotTable : Fin 6 → Option (Fin 6) :=
  ![none, none, none, some 2, some 1, none]

private theorem cycle_reduced_pivots (j p : Fin 6) :
    LeadingAt (fun i => triangleCycleReducedMatrix F i j) p ↔ triangleCyclePivotTable j = some p := by
  apply pivot_table_iff
  · intro j p actual
    fin_cases j <;> simp [triangleCyclePivotTable] at actual
    all_goals
      subst p
      refine ⟨by simp [triangleCycleReducedMatrix], ?_⟩
      intro i later
      fin_cases i <;> norm_num [Fin.lt_def] at later <;> simp [triangleCycleReducedMatrix]
  · intro j none_j i
    fin_cases j <;> simp [triangleCyclePivotTable] at none_j
    all_goals fin_cases i <;> simp [triangleCycleReducedMatrix]

/-- A complete, legal two-subtraction reduction in the grade order.

Math Workspace anchor: h-07a269375c2c4dc9 -/
def triangleCycleReduction : (triangleCycleBoundary F).Reduction where
  reduction :=
    { basis := cycle_basis F
      reduced := triangleCycleReducedMatrix F
      formula := by
        ext i j
        change triangleCycleReducedMatrix F i j = (cycle_matrix F * cycle_basis F) i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_succ, cycle_matrix, cycle_basis, triangleCycleReducedMatrix]
      diag := by
        intro i
        fin_cases i <;> simp [cycle_basis]
      upper := by
        intro i j earlier
        fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at earlier <;> simp [cycle_basis]
      basis_degree := by
        intro i j nonzero
        change cycle_degrees i = cycle_degrees j
        fin_cases i <;> fin_cases j <;> norm_num [cycle_basis] at nonzero <;> decide
      reduced_degree := by
        intro i j nonzero
        change cycle_degrees j = cycle_degrees i + 1
        fin_cases i <;> fin_cases j <;> norm_num [triangleCycleReducedMatrix] at nonzero <;> decide
      lastColumn := 5
      history := cycle_trace F }
  reduced := by
    intro j k p _ _ j_leading k_leading
    have j_pivot := (cycle_reduced_pivots F j p).mp j_leading
    have k_pivot := (cycle_reduced_pivots F k p).mp k_leading
    have allowed (j : Fin 6) (some_p : triangleCyclePivotTable j = some p) :
        j = 3 ∨ j = 4 := by
      fin_cases j <;> simp [triangleCyclePivotTable] at some_p <;> decide
    have options_j := allowed j j_pivot
    have options_k := allowed k k_pivot
    rcases options_j with rfl | rfl <;> rcases options_k with rfl | rfl <;>
      first | rfl | exact (absurd (j_pivot.trans k_pivot.symm) (by decide))

/-- Math Workspace anchor: h-07a269375c2c4dc9 -/
theorem triangleCycle_pivots (j p : Fin 6) :
    LeadingAt (fun i => (triangleCycleReduction F).reduction.reduced i j) p ↔
      triangleCyclePivotTable j = some p :=
  cycle_reduced_pivots F j p

/-- The final edge now represents the cycle 01 + 12 - 02 in the original basis.

Math Workspace anchor: h-07a269375c2c4dc9 -/
theorem triangleCycle_last_generator :
    (fun i => (triangleCycleReduction F).reduction.basis i 5) = (![0, 0, 0, 1, -1, 1] : Fin 6 → F) := by
  funext i
  change cycle_basis F i 5 = _
  fin_cases i <;> simp [cycle_basis]

/-- Three degree-zero births and one degree-one birth exhaust the zero columns.

Math Workspace anchor: h-07a269375c2c4dc9 -/
theorem triangleCycle_birth_labels (k : ℕ) (j : Fin 6) :
    ((fun i => (triangleCycleReduction F).reduction.reduced i j) = 0 ∧
        (triangleCycleBoundary F).degree j = k) ↔
      (j.val < 3 ∧ k = 0) ∨ (j.val = 5 ∧ k = 1) := by
  rw [zero_column_iff_pivot_none (triangleCycle_pivots F)]
  change (triangleCyclePivotTable j = none ∧ cycle_degrees j = k) ↔ _
  fin_cases j <;> norm_num [triangleCyclePivotTable, cycle_degrees] <;> tauto

/-- Math Workspace anchor: h-07a269375c2c4dc9 -/
theorem triangleCycle_no_births_above_one (k : ℕ) (above : 1 < k) :
    IsEmpty ((triangleCycleReduction F).Births k) :=
  ⟨fun i => by
    have allowed := (triangleCycle_birth_labels F k i.val).1 i.property
    omega⟩

/-- At birth rows 0, 1, 2 and 5 the deaths are respectively infinity, 4, 3
and infinity. Entries at all other rows are unused. -/
def triangleCycleDeaths : Fin 6 → WithTop ℝ :=
  ![⊤, ((4 : ℝ) : WithTop ℝ), ((3 : ℝ) : WithTop ℝ), ⊤, ⊤, ⊤]

private theorem cycle_unpaired_row (p : Fin 6) (not_v1 : p ≠ 1) (not_v2 : p ≠ 2) (j : Fin 6) :
    ¬ LeadingAt (fun i => (triangleCycleReduction F).reduction.reduced i j) p := by
  rw [triangleCycle_pivots]
  fin_cases j <;> simp [triangleCyclePivotTable, Ne.symm not_v1, Ne.symm not_v2]

theorem triangleCycle_real_death (k : ℕ) (i : (triangleCycleReduction F).Births k) :
    realDeath (triangleCycleReduction F) (fun j => (triangleCycleGrades j : ℝ)) k i =
      triangleCycleDeaths i.val := by
  have allowed := (triangleCycle_birth_labels F k i.val).1 i.property
  have value : i.val.val = 0 ∨ i.val.val = 1 ∨ i.val.val = 2 ∨ i.val.val = 5 := by omega
  rcases value with row | row | row | row
  · have physical : i.val = 0 := Fin.ext row
    rw [physical]
    apply real_death_at_unpaired
    rw [physical]
    exact fun j => cycle_unpaired_row F 0 (by decide) (by decide) j
  · have physical : i.val = 1 := Fin.ext row
    rw [physical]
    have pivot := (triangleCycle_pivots F 4 i.val).2 (by rw [physical]; rfl)
    exact real_death_at_pivot (triangleCycleReduction F) _ i pivot
  · have physical : i.val = 2 := Fin.ext row
    rw [physical]
    have pivot := (triangleCycle_pivots F 3 i.val).2 (by rw [physical]; rfl)
    exact real_death_at_pivot (triangleCycleReduction F) _ i pivot
  · have physical : i.val = 5 := Fin.ext row
    rw [physical]
    apply real_death_at_unpaired
    rw [physical]
    exact fun j => cycle_unpaired_row F 5 (by decide) (by decide) j

/-- The actual ordinary homology diagram has intervals [0,∞), [1,4), [2,3)
in degree zero, and [6,∞) in degree one. The label description applies to
every degree and to all real thresholds.

Math Workspace anchor: h-07a269375c2c4dc9 -/
def triangleCycleHomologyIntervals (k : ℕ) :
    realFilteredHomology (triangleCycleBoundary F) (fun j => (triangleCycleGrades j : ℝ))
      (monotone_real_grades (triangleCycleBoundary F)) k ≅
      realIntervalDiagram F (fun i : (triangleCycleReduction F).Births k => (triangleCycleGrades i.val : ℝ))
        (fun i => triangleCycleDeaths i.val) :=
  homology_intervals_of_deaths (triangleCycleReduction F) k triangleCycleDeaths (triangleCycle_real_death F k)

end

end MathLibrary.Topology.Persistence.BoundaryIntervals.TriangleExamples
