import MathLibrary.Topology.PersistenceComparison.TriangleReductionSupport

/-!
# Reduction of the filtered boundary of a filled triangle
-/

open Matrix CategoryTheory

namespace MathLibrary.Topology.Persistence.BoundaryIntervals.TriangleExamples

open RipsStages SimplicialPrism Stability

noncomputable section

variable (F : Type*) [Field F]

/-- Three vertices, the oriented edges 01, 12, 02, and the oriented face 012. -/
def filledTriangleFaces : Fin 7 → FaceLabel (Fin 3) :=
  ![⟨[0], by decide⟩, ⟨[1], by decide⟩, ⟨[2], by decide⟩,
    ⟨[0, 1], by decide⟩, ⟨[1, 2], by decide⟩, ⟨[0, 2], by decide⟩, ⟨[0, 1, 2], by decide⟩]

private def filled_matrix (K : Type*) [Ring K] : Matrix (Fin 7) (Fin 7) K :=
  !![0, 0, 0, -1,  0, -1,  0;
     0, 0, 0,  1, -1,  0,  0;
     0, 0, 0,  0,  1,  1,  0;
     0, 0, 0,  0,  0,  0,  1;
     0, 0, 0,  0,  0,  0,  1;
     0, 0, 0,  0,  0,  0, -1;
     0, 0, 0,  0,  0,  0,  0]

def filledTriangleGrades : Fin 7 → ℕ := ![0, 0, 0, 1, 2, 3, 5]

private def filled_degrees : Fin 7 → ℕ := ![0, 0, 0, 1, 1, 1, 2]

/-- The ordered filtered boundary on all seven nonempty faces. -/
def filledTriangleBoundary : FilteredBoundary F 7 where
  boundary := filled_matrix F
  degree := filled_degrees
  grade := filledTriangleGrades
  square_zero := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, filled_matrix]
  boundary_degree := by
    intro i j nonzero
    fin_cases i <;> fin_cases j <;> norm_num [filled_matrix] at nonzero <;> decide
  boundary_upper := by
    intro i j earlier
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.le_def] at earlier <;> simp [filled_matrix]
  monotone_grade := by
    intro i j earlier
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.le_def, filledTriangleGrades] at *

/-- The matrix is the restriction of the actual oriented simplicial boundary.

Math Workspace anchor: h-02d6ebe1796c525b -/
theorem filledTriangle_boundary_entry (i j : Fin 7) :
    (filledTriangleBoundary F).boundary i j =
      (totalIntegralMatrix (filledTriangleFaces i) (filledTriangleFaces j) : F) := by
  change filled_matrix F i j = _
  rw [face_coefficient]
  fin_cases i <;> fin_cases j <;>
    norm_num [filled_matrix, filledTriangleFaces, faceWords, alternating, Fin.ext_iff] <;> decide

theorem filledTriangle_boundary_degree (i : Fin 7) :
    (filledTriangleBoundary F).degree i = (filledTriangleFaces i).degree := by
  change filled_degrees i = _
  fin_cases i <;> decide

/-- The third edge, after subtracting edge 12, has the boundary of edge 01. -/
def filledTriangleMiddleMatrix : Matrix (Fin 7) (Fin 7) F :=
  !![0, 0, 0, -1,  0, -1,  0;
     0, 0, 0,  1, -1,  1,  0;
     0, 0, 0,  0,  1,  0,  0;
     0, 0, 0,  0,  0,  0,  1;
     0, 0, 0,  0,  0,  0,  1;
     0, 0, 0,  0,  0,  0, -1;
     0, 0, 0,  0,  0,  0,  0]

def filledTriangleReducedMatrix : Matrix (Fin 7) (Fin 7) F :=
  !![0, 0, 0, -1,  0, 0,  0;
     0, 0, 0,  1, -1, 0,  0;
     0, 0, 0,  0,  1, 0,  0;
     0, 0, 0,  0,  0, 0,  1;
     0, 0, 0,  0,  0, 0,  1;
     0, 0, 0,  0,  0, 0, -1;
     0, 0, 0,  0,  0, 0,  0]

private def filled_basis : Matrix (Fin 7) (Fin 7) F :=
  !![1, 0, 0, 0, 0,  0, 0;
     0, 1, 0, 0, 0,  0, 0;
     0, 0, 1, 0, 0,  0, 0;
     0, 0, 0, 1, 0, -1, 0;
     0, 0, 0, 0, 1, -1, 0;
     0, 0, 0, 0, 0,  1, 0;
     0, 0, 0, 0, 0,  0, 1]

private theorem filled_first_pivots :
    LeadingAt (fun i => filled_matrix F i 5) 2 ∧ LeadingAt (fun i => filled_matrix F i 4) 2 := by
  constructor
  all_goals
    refine ⟨by simp [filled_matrix], ?_⟩
    intro i later
    fin_cases i <;> norm_num [Fin.lt_def] at later <;> simp [filled_matrix]

private theorem filled_second_pivots :
    LeadingAt (fun i => filledTriangleMiddleMatrix F i 5) 1 ∧
      LeadingAt (fun i => filledTriangleMiddleMatrix F i 3) 1 := by
  constructor
  all_goals
    refine ⟨by simp [filledTriangleMiddleMatrix], ?_⟩
    intro i later
    fin_cases i <;> norm_num [Fin.lt_def] at later <;> simp [filledTriangleMiddleMatrix]

/-- Math Workspace anchor: h-02d6ebe1796c525b -/
theorem filledTriangle_first_subtraction :
    subtract_column (filledTriangleBoundary F).boundary 5 4 1 = filledTriangleMiddleMatrix F := by
  ext i j
  change subtract_column (filled_matrix F) 5 4 1 i j = _
  fin_cases i <;> fin_cases j <;>
    norm_num [subtract_column, Matrix.updateCol_apply, Fin.ext_iff, filled_matrix, filledTriangleMiddleMatrix]
  all_goals
    first
    | change (-1 : F) - 0 = -1; simp
    | change (0 : F) - (-1) = 1; simp
    | change (1 : F) - 1 = 0; simp
    | change (0 : F) - 0 = 0; simp

/-- Math Workspace anchor: h-02d6ebe1796c525b -/
theorem filledTriangle_second_subtraction :
    subtract_column (filledTriangleMiddleMatrix F) 5 3 1 = filledTriangleReducedMatrix F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [subtract_column, Matrix.updateCol_apply, Fin.ext_iff, filledTriangleMiddleMatrix,
      filledTriangleReducedMatrix]
  all_goals
    first
    | change (-1 : F) - (-1) = 0; simp
    | change (1 : F) - 1 = 0; simp
    | change (0 : F) - 0 = 0; simp

private theorem filled_basis_subtractions :
    subtract_column (subtract_column (1 : Matrix (Fin 7) (Fin 7) F) 5 4 1) 5 3 1 = filled_basis F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [subtract_column, Matrix.updateCol_apply, Matrix.one_apply, Fin.ext_iff, filled_basis]

private theorem filled_trace :
    ColumnReductionTrace (filledTriangleBoundary F).boundary 5 (filled_basis F) (filledTriangleReducedMatrix F) := by
  have first := cancel_equal_pivots (j := 5) (k := 4) (p := 2) (by decide) (by decide)
    (filled_first_pivots F).1 (filled_first_pivots F).2 rfl ColumnReductionTrace.start
  change ColumnReductionTrace (filledTriangleBoundary F).boundary 5
    (subtract_column 1 5 4 1) (subtract_column (filledTriangleBoundary F).boundary 5 4 1) at first
  rw [filledTriangle_first_subtraction] at first
  have second := cancel_equal_pivots (j := 5) (k := 3) (p := 1) (by decide) (by decide)
    (filled_second_pivots F).1 (filled_second_pivots F).2 rfl first
  simpa only [filledTriangle_second_subtraction, filled_basis_subtractions] using second

/-- The pivots pair vertex 1 with edge 01, vertex 2 with edge 12, and edge
02 with the two-simplex 012. -/
def filledTrianglePivotTable : Fin 7 → Option (Fin 7) :=
  ![none, none, none, some 1, some 2, none, some 5]

private theorem filled_reduced_pivots (j p : Fin 7) :
    LeadingAt (fun i => filledTriangleReducedMatrix F i j) p ↔ filledTrianglePivotTable j = some p := by
  apply pivot_table_iff
  · intro j p actual
    fin_cases j <;> simp [filledTrianglePivotTable] at actual
    all_goals
      subst p
      refine ⟨by simp [filledTriangleReducedMatrix], ?_⟩
      intro i later
      fin_cases i <;> norm_num [Fin.lt_def] at later <;> simp [filledTriangleReducedMatrix]
  · intro j none_j i
    fin_cases j <;> simp [filledTrianglePivotTable] at none_j
    all_goals fin_cases i <;> simp [filledTriangleReducedMatrix]

/-- The authentic two-cancellation trace, followed by the untouched face column.

Math Workspace anchor: h-02d6ebe1796c525b -/
def filledTriangleReduction : (filledTriangleBoundary F).Reduction where
  reduction :=
    { basis := filled_basis F
      reduced := filledTriangleReducedMatrix F
      formula := by
        ext i j
        change filledTriangleReducedMatrix F i j = (filled_matrix F * filled_basis F) i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_succ, filled_matrix, filled_basis, filledTriangleReducedMatrix]
      diag := by
        intro i
        fin_cases i <;> simp [filled_basis]
      upper := by
        intro i j earlier
        fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at earlier <;> simp [filled_basis]
      basis_degree := by
        intro i j nonzero
        change filled_degrees i = filled_degrees j
        fin_cases i <;> fin_cases j <;> norm_num [filled_basis] at nonzero <;> decide
      reduced_degree := by
        intro i j nonzero
        change filled_degrees j = filled_degrees i + 1
        fin_cases i <;> fin_cases j <;> norm_num [filledTriangleReducedMatrix] at nonzero <;> decide
      lastColumn := 5
      history := filled_trace F }
  reduced := by
    intro j k p _ _ j_leading k_leading
    have j_pivot := (filled_reduced_pivots F j p).mp j_leading
    have k_pivot := (filled_reduced_pivots F k p).mp k_leading
    have allowed (j : Fin 7) (some_p : filledTrianglePivotTable j = some p) :
        j = 3 ∨ j = 4 ∨ j = 6 := by
      fin_cases j <;> simp [filledTrianglePivotTable] at some_p <;> decide
    have options_j := allowed j j_pivot
    have options_k := allowed k k_pivot
    rcases options_j with rfl | rfl | rfl <;> rcases options_k with rfl | rfl | rfl <;>
      first | rfl | exact (absurd (j_pivot.trans k_pivot.symm) (by decide))

/-- Math Workspace anchor: h-02d6ebe1796c525b -/
theorem filledTriangle_pivots (j p : Fin 7) :
    LeadingAt (fun i => (filledTriangleReduction F).reduction.reduced i j) p ↔
      filledTrianglePivotTable j = some p :=
  filled_reduced_pivots F j p

/-- The reduced edge column represents 02 - 01 - 12 in the original basis.

Math Workspace anchor: h-02d6ebe1796c525b -/
theorem filledTriangle_cycle_generator :
    (fun i => (filledTriangleReduction F).reduction.basis i 5) = (![0, 0, 0, -1, -1, 1, 0] : Fin 7 → F) := by
  funext i
  change filled_basis F i 5 = _
  fin_cases i <;> simp [filled_basis]

/-- The actual boundary of the face is minus this cycle.

Math Workspace anchor: h-02d6ebe1796c525b -/
theorem filledTriangle_face_kills_cycle :
    (fun i => (filledTriangleBoundary F).boundary i 6) =
      -(fun i => (filledTriangleReduction F).reduction.basis i 5) := by
  rw [filledTriangle_cycle_generator]
  funext i
  change filled_matrix F i 6 = _
  fin_cases i <;> simp [filled_matrix]

/-- Math Workspace anchor: h-02d6ebe1796c525b -/
theorem filledTriangle_birth_labels (k : ℕ) (j : Fin 7) :
    ((fun i => (filledTriangleReduction F).reduction.reduced i j) = 0 ∧
        (filledTriangleBoundary F).degree j = k) ↔
      (j.val < 3 ∧ k = 0) ∨ (j.val = 5 ∧ k = 1) := by
  rw [zero_column_iff_pivot_none (filledTriangle_pivots F)]
  change (filledTrianglePivotTable j = none ∧ filled_degrees j = k) ↔ _
  fin_cases j <;> norm_num [filledTrianglePivotTable, filled_degrees] <;> tauto

/-- Math Workspace anchor: h-02d6ebe1796c525b -/
theorem filledTriangle_no_births_above_one (k : ℕ) (above : 1 < k) :
    IsEmpty ((filledTriangleReduction F).Births k) :=
  ⟨fun i => by
    have allowed := (filledTriangle_birth_labels F k i.val).1 i.property
    omega⟩

/-- At birth rows 0, 1, 2 and 5 the deaths are respectively infinity, 1, 2
and 5. Entries at all other rows are unused. -/
def filledTriangleDeaths : Fin 7 → WithTop ℝ :=
  ![⊤, ((1 : ℝ) : WithTop ℝ), ((2 : ℝ) : WithTop ℝ), ⊤, ⊤, ((5 : ℝ) : WithTop ℝ), ⊤]

private theorem filled_zero_unpaired (j : Fin 7) :
    ¬ LeadingAt (fun i => (filledTriangleReduction F).reduction.reduced i j) 0 := by
  rw [filledTriangle_pivots]
  fin_cases j <;> norm_num [filledTrianglePivotTable, Fin.ext_iff] <;> decide

theorem filledTriangle_real_death (k : ℕ) (i : (filledTriangleReduction F).Births k) :
    realDeath (filledTriangleReduction F) (fun j => (filledTriangleGrades j : ℝ)) k i =
      filledTriangleDeaths i.val := by
  have allowed := (filledTriangle_birth_labels F k i.val).1 i.property
  have value : i.val.val = 0 ∨ i.val.val = 1 ∨ i.val.val = 2 ∨ i.val.val = 5 := by omega
  rcases value with row | row | row | row
  · have physical : i.val = 0 := Fin.ext row
    rw [physical]
    apply real_death_at_unpaired
    rw [physical]
    exact filled_zero_unpaired F
  · have physical : i.val = 1 := Fin.ext row
    rw [physical]
    have pivot := (filledTriangle_pivots F 3 i.val).2 (by rw [physical]; rfl)
    have death := real_death_at_pivot (filledTriangleReduction F)
      (fun j => (filledTriangleGrades j : ℝ)) i pivot
    change _ = ((↑(1 : ℕ) : ℝ) : WithTop ℝ) at death
    simpa only [Nat.cast_one] using death
  · have physical : i.val = 2 := Fin.ext row
    rw [physical]
    have pivot := (filledTriangle_pivots F 4 i.val).2 (by rw [physical]; rfl)
    exact real_death_at_pivot (filledTriangleReduction F) _ i pivot
  · have physical : i.val = 5 := Fin.ext row
    rw [physical]
    have pivot := (filledTriangle_pivots F 6 i.val).2 (by rw [physical]; rfl)
    exact real_death_at_pivot (filledTriangleReduction F) _ i pivot

/-- The actual ordinary homology diagram has intervals [0,∞), [0,1), [0,2)
in degree zero, and [3,5) in degree one. The label description applies to
every degree and to all real thresholds.

Math Workspace anchor: h-02d6ebe1796c525b -/
def filledTriangleHomologyIntervals (k : ℕ) :
    realFilteredHomology (filledTriangleBoundary F) (fun j => (filledTriangleGrades j : ℝ))
      (monotone_real_grades (filledTriangleBoundary F)) k ≅
      realIntervalDiagram F (fun i : (filledTriangleReduction F).Births k => (filledTriangleGrades i.val : ℝ))
        (fun i => filledTriangleDeaths i.val) :=
  homology_intervals_of_deaths (filledTriangleReduction F) k filledTriangleDeaths (filledTriangle_real_death F k)

end

end MathLibrary.Topology.Persistence.BoundaryIntervals.TriangleExamples
