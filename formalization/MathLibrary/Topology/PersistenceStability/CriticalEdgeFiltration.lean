import MathLibrary.Topology.PersistenceStability.TwoPointRipsBarcode
import MathLibrary.Topology.RipsStages.RealMatrixIntervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A finite interval that becomes empty at a critical edge grade
-/

open Matrix CategoryTheory

namespace MathLibrary.Topology.Persistence.Stability

open BoundaryIntervals PersistenceStability RipsStages SimplicialPrism

noncomputable section

/-- Both vertices enter at zero and the edge enters at twice the perturbation.

Math Workspace anchor: h-4bc1c5d9c47eb5fc -/
def criticalEdgeFirst (ε : ℝ) : Fin 2 → Fin 2 → ℝ := twoPointDist (2 * ε)

/-- The first vertex enters at zero, and the second vertex and edge enter together.
The raw Rips condition tests the diagonal entries as well as the cross distance.

Math Workspace anchor: h-4bc1c5d9c47eb5fc -/
def criticalEdgeSecond (ε : ℝ) (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 0 then 0 else ε

/-- A barcode with one interval, born at zero and never dying.

Math Workspace anchor: h-4bc1c5d9c47eb5fc -/
def criticalEdgeInfiniteBarcode : Unit → Interval :=
  fun _ => ⟨0, ⊤, WithTop.coe_lt_top 0⟩

private def vertex_label (i : Fin 2) : FaceLabel (Fin 2) := ⟨[i], by simp⟩

private def edge_label : FaceLabel (Fin 2) := ⟨[0, 1], by decide⟩

@[simp] private theorem vertex_vertices (i : Fin 2) : (vertex_label i).vertices = {i} := by
  simp [vertex_label, FaceLabel.vertices]

@[simp] private theorem edge_vertices : edge_label.vertices = {0, 1} := by decide

private theorem vertex_ne_edge (i : Fin 2) : vertex_label i ≠ edge_label := by
  intro equal
  have lengths := congrArg (fun s : FaceLabel (Fin 2) => s.val.length) equal
  cases lengths

private theorem nonempty_two_vertex_sets :
    ∀ s : Finset (Fin 2), s.Nonempty → s = {0} ∨ s = {1} ∨ s = {0, 1} := by decide

private theorem all_edge_labels (s : FaceLabel (Fin 2)) :
    s = vertex_label 0 ∨ s = vertex_label 1 ∨ s = edge_label := by
  rcases nonempty_two_vertex_sets s.vertices s.vertices_nonempty with left | right | both
  · exact Or.inl (FaceLabel.vertices_injective (left.trans (vertex_vertices 0).symm))
  · exact Or.inr (Or.inl (FaceLabel.vertices_injective (right.trans (vertex_vertices 1).symm)))
  · exact Or.inr (Or.inr (FaceLabel.vertices_injective (both.trans edge_vertices.symm)))

private theorem threshold_vertex (d : Fin 2 → Fin 2 → ℝ) (v : Fin 2) :
    FaceLabel.threshold d (vertex_label v) = d v v := by
  apply le_antisymm
  · apply (FaceLabel.threshold_le_iff d (vertex_label v) _).mpr
    intro i hi j hj
    have hi' : i = v := by simpa only [vertex_vertices, Finset.mem_singleton] using hi
    have hj' : j = v := by simpa only [vertex_vertices, Finset.mem_singleton] using hj
    rw [hi', hj']
  · have present : v ∈ (vertex_label v).vertices := by simp
    exact (FaceLabel.threshold_le_iff d (vertex_label v) _).mp le_rfl v present v present

private theorem threshold_edge (d : Fin 2 → Fin 2 → ℝ) :
    FaceLabel.threshold d edge_label = max (max (d 0 0) (d 0 1)) (max (d 1 0) (d 1 1)) := by
  apply le_antisymm
  · apply (FaceLabel.threshold_le_iff d edge_label _).mpr
    intro i _ j _
    fin_cases i <;> fin_cases j
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · have has0 : (0 : Fin 2) ∈ edge_label.vertices := by simp
    have has1 : (1 : Fin 2) ∈ edge_label.vertices := by simp
    have le := (FaceLabel.threshold_le_iff d edge_label _).mp le_rfl
    exact max_le (max_le (le 0 has0 0 has0) (le 0 has0 1 has1))
      (max_le (le 1 has1 0 has0) (le 1 has1 1 has1))

private theorem first_edge_grade (ε : ℝ) (hε : 0 < ε) :
    FaceLabel.threshold (criticalEdgeFirst ε) edge_label = 2 * ε := by
  have bound : 0 ≤ 2 * ε := (mul_pos (by norm_num : (0 : ℝ) < 2) hε).le
  rw [threshold_edge]
  simp [criticalEdgeFirst, twoPointDist, max_eq_right bound, max_eq_left bound]

private theorem second_edge_grade (ε : ℝ) (hε : 0 < ε) :
    FaceLabel.threshold (criticalEdgeSecond ε) edge_label = ε := by
  rw [threshold_edge]
  simp [criticalEdgeSecond, max_eq_right hε.le]

private theorem edge_filtration_faces (d : Fin 2 → Fin 2 → ℝ) (r : ℝ) (s : Finset (Fin 2)) :
    s ∈ (Rips.rips d r).faces ↔
      (s = {0} ∧ d 0 0 ≤ r) ∨ (s = {1} ∧ d 1 1 ≤ r) ∨
        (s = {0, 1} ∧ FaceLabel.threshold d edge_label ≤ r) := by
  constructor
  · intro hs
    let label := FaceLabel.of_vertices s hs.1
    have vertices : label.vertices = s := FaceLabel.vertices_of_vertices s hs.1
    have entered := (FaceLabel.mem_rips_iff_threshold_le d label r).mp (vertices.symm ▸ hs)
    rcases all_edge_labels label with left | right | both
    · rw [left, threshold_vertex] at entered
      rw [left, vertex_vertices] at vertices
      exact Or.inl ⟨vertices.symm, entered⟩
    · rw [right, threshold_vertex] at entered
      rw [right, vertex_vertices] at vertices
      exact Or.inr (Or.inl ⟨vertices.symm, entered⟩)
    · rw [both] at entered
      rw [both, edge_vertices] at vertices
      exact Or.inr (Or.inr ⟨vertices.symm, entered⟩)
  · rintro (⟨rfl, left⟩ | ⟨rfl, right⟩ | ⟨rfl, both⟩)
    · simpa only [vertex_vertices] using (FaceLabel.mem_rips_iff_threshold_le d (vertex_label 0) r).mpr
        ((threshold_vertex d 0).symm ▸ left)
    · simpa only [vertex_vertices] using (FaceLabel.mem_rips_iff_threshold_le d (vertex_label 1) r).mpr
        ((threshold_vertex d 1).symm ▸ right)
    · simpa only [edge_vertices] using (FaceLabel.mem_rips_iff_threshold_le d edge_label r).mpr both

/-- Math Workspace anchor: h-4bc1c5d9c47eb5fc -/
theorem criticalEdge_first_faces (ε : ℝ) (hε : 0 < ε) (r : ℝ) (s : Finset (Fin 2)) :
    s ∈ (Rips.rips (criticalEdgeFirst ε) r).faces ↔
      (s = {0} ∧ 0 ≤ r) ∨ (s = {1} ∧ 0 ≤ r) ∨ (s = {0, 1} ∧ 2 * ε ≤ r) := by
  rw [edge_filtration_faces, first_edge_grade ε hε]
  simp [criticalEdgeFirst, twoPointDist]

/-- Math Workspace anchor: h-4bc1c5d9c47eb5fc -/
theorem criticalEdge_second_faces (ε : ℝ) (hε : 0 < ε) (r : ℝ) (s : Finset (Fin 2)) :
    s ∈ (Rips.rips (criticalEdgeSecond ε) r).faces ↔
      (s = {0} ∧ 0 ≤ r) ∨ (s = {1} ∧ ε ≤ r) ∨ (s = {0, 1} ∧ ε ≤ r) := by
  rw [edge_filtration_faces, second_edge_grade ε hε]
  simp [criticalEdgeSecond]

private def coordinate (d : Fin 2 → Fin 2 → ℝ) (s : FaceLabel (Fin 2)) : FaceIndex (Fin 2) :=
  (enumerateFaces d).symm s

@[simp] private theorem at_coordinate (d : Fin 2 → Fin 2 → ℝ) (s : FaceLabel (Fin 2)) :
    enumerateFaces d (coordinate d s) = s :=
  (enumerateFaces d).apply_symm_apply s

private theorem coordinate_of_label {d : Fin 2 → Fin 2 → ℝ} {i : FaceIndex (Fin 2)}
    {s : FaceLabel (Fin 2)} (label : enumerateFaces d i = s) : i = coordinate d s :=
  (enumerateFaces d).injective (label.trans (at_coordinate d s).symm)

variable {F : Type} [Field F]

private theorem nonzero_column_is_edge (d : Fin 2 → Fin 2 → ℝ)
    {i j : FaceIndex (Fin 2)} (nonzero : (ripsFilteredBoundary d F).boundary i j ≠ 0) :
    j = coordinate d edge_label := by
  have degree := (ripsFilteredBoundary d F).boundary_degree i j nonzero
  change (enumerateFaces d j).degree = (enumerateFaces d i).degree + 1 at degree
  rcases all_edge_labels (enumerateFaces d j) with first | second | edge
  · simp [first, vertex_label, FaceLabel.degree] at degree
  · simp [second, vertex_label, FaceLabel.degree] at degree
  · exact coordinate_of_label edge

private theorem signed_edge_boundary :
    totalBoundary (FreeAbelianGroup.of edge_label) =
      FreeAbelianGroup.of (vertex_label 1) - FreeAbelianGroup.of (vertex_label 0) := by
  rw [totalBoundary, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, totalInclude_of]
  change totalRead (boundary (word [0, 1])) = _
  have terms : boundaryOn ([0, 1] : List (Fin 2)) = word [1] - word [0] := by simp [boundaryOn]
  rw [boundary_word, terms, map_sub]
  exact congrArg₂ (· - ·) (totalRead_of (vertex_label 1)) (totalRead_of (vertex_label 0))

private theorem edge_coefficient_at_one (F : Type) [Field F] :
    totalFieldMatrix F (vertex_label 1) edge_label = 1 := by
  change ((totalIntegralMatrix (vertex_label 1) edge_label : ℤ) : F) = _
  rw [totalIntegralMatrix_entry, signed_edge_boundary, map_sub]
  have different : vertex_label 0 ≠ vertex_label 1 := by decide
  simp [totalCoefficient, different]

/-- The actual matrix is already reduced because it has only one nonzero column. -/
private def edge_reduction (d : Fin 2 → Fin 2 → ℝ) (F : Type) [Field F] :
    (ripsFilteredBoundary d F).Reduction where
  reduction :=
    { basis := 1
      reduced := (ripsFilteredBoundary d F).boundary
      formula := (mul_one _).symm
      diag := fun i => Matrix.one_apply_eq i
      upper := fun _ _ h => Matrix.one_apply_ne (ne_of_gt h)
      basis_degree := fun i j h => by
        by_contra unequal
        exact h (Matrix.one_apply_ne (fun eq => unequal (congrArg (ripsFilteredBoundary d F).degree eq)))
      reduced_degree := (ripsFilteredBoundary d F).boundary_degree
      lastColumn := 0
      history := ColumnReductionTrace.start }
  reduced := by
    intro j k _ _ _ first second
    exact (nonzero_column_is_edge d first.1).trans (nonzero_column_is_edge d second.1).symm

private def vertex_birth (d : Fin 2 → Fin 2 → ℝ) (F : Type) [Field F] (v : Fin 2) :
    (edge_reduction d F).Births 0 :=
  ⟨coordinate d (vertex_label v), by
    constructor
    · funext i
      by_contra h
      exact vertex_ne_edge v ((enumerateFaces d).symm.injective (nonzero_column_is_edge d h))
    · change (enumerateFaces d (coordinate d (vertex_label v))).degree = 0
      rw [at_coordinate]
      rfl⟩

private theorem vertex_birth_value (d : Fin 2 → Fin 2 → ℝ) (F : Type) [Field F] (v : Fin 2) :
    intervalBirth (edge_reduction d F) 0 (vertex_birth d F v) = d v v := by
  change (ordered_levels d ((enumerateFaces d (coordinate d (vertex_label v))).grade d)).val = _
  rw [at_coordinate, FaceLabel.grade_level, threshold_vertex]

private theorem vertex_birth_cases (d : Fin 2 → Fin 2 → ℝ) (F : Type) [Field F]
    (b : (edge_reduction d F).Births 0) : b = vertex_birth d F 0 ∨ b = vertex_birth d F 1 := by
  rcases all_edge_labels (enumerateFaces d b.val) with left | right | edge
  · exact Or.inl (Subtype.ext (coordinate_of_label left))
  · exact Or.inr (Subtype.ext (coordinate_of_label right))
  · have degree : (enumerateFaces d b.val).degree = 0 := b.property.2
    simp [edge, edge_label, FaceLabel.degree] at degree

private theorem second_first_vertex_before_second (ε : ℝ) (hε : 0 < ε) :
    coordinate (criticalEdgeSecond ε) (vertex_label 0) <
      coordinate (criticalEdgeSecond ε) (vertex_label 1) := by
  let d := criticalEdgeSecond ε
  have grades : (vertex_label 0).grade d < (vertex_label 1).grade d := by
    apply (ordered_levels d).lt_iff_lt.mp
    change (ordered_levels d ((vertex_label 0).grade d)).val <
      (ordered_levels d ((vertex_label 1).grade d)).val
    simpa only [FaceLabel.grade_level, threshold_vertex, d, criticalEdgeSecond,
      show (0 : Fin 2) = 0 from rfl, show (1 : Fin 2) ≠ 0 by decide,
      true_and, false_and, if_true, if_false] using hε
  apply (enumerateFaces_key_lt_iff d _ _).mp
  rw [at_coordinate, at_coordinate]
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl grades)

private theorem second_edge_pivot (ε : ℝ) (hε : 0 < ε) (F : Type) [Field F] :
    LeadingAt (fun i => (edge_reduction (criticalEdgeSecond ε) F).reduction.reduced i
      (coordinate (criticalEdgeSecond ε) edge_label))
      (coordinate (criticalEdgeSecond ε) (vertex_label 1)) := by
  let d := criticalEdgeSecond ε
  constructor
  · change totalFieldMatrix F (enumerateFaces d (coordinate d (vertex_label 1)))
      (enumerateFaces d (coordinate d edge_label)) ≠ 0
    rw [at_coordinate, at_coordinate, edge_coefficient_at_one]
    exact one_ne_zero
  · intro i above
    rcases all_edge_labels (enumerateFaces d i) with left | right | edge
    · rw [coordinate_of_label left] at above
      exact ((second_first_vertex_before_second ε hε).not_ge above.le).elim
    · rw [coordinate_of_label right] at above
      exact (lt_irrefl _ above).elim
    · change (ripsFilteredBoundary d F).boundary i (coordinate d edge_label) = 0
      rw [coordinate_of_label edge]
      exact (ripsFilteredBoundary d F).boundary_upper _ _ le_rfl

private theorem second_first_vertex_unpaired (ε : ℝ) (hε : 0 < ε) (F : Type) [Field F] :
    ¬ ∃ j, LeadingAt (fun i => (edge_reduction (criticalEdgeSecond ε) F).reduction.reduced i j)
      (coordinate (criticalEdgeSecond ε) (vertex_label 0)) := by
  rintro ⟨j, leading⟩
  have column := nonzero_column_is_edge (criticalEdgeSecond ε) leading.1
  subst j
  exact (second_first_vertex_before_second ε hε).ne
    (leadingAt_unique leading (second_edge_pivot ε hε F))

private theorem second_death_first (ε : ℝ) (hε : 0 < ε) (F : Type) [Field F] :
    intervalDeath (edge_reduction (criticalEdgeSecond ε) F) 0
      (vertex_birth (criticalEdgeSecond ε) F 0) = ⊤ := by
  classical
  let d := criticalEdgeSecond ε
  let o := edge_reduction d F
  have absent : ¬ ∃ j, LeadingAt (fun i => o.reduction.reduced i j) (vertex_birth d F 0).val :=
    second_first_vertex_unpaired ε hε F
  change WithTop.map (realLevel d)
    (if h : ∃ j, LeadingAt (fun i => o.reduction.reduced i j) (vertex_birth d F 0).val then
      ((enumerateFaces d (Classical.choose h)).grade d : WithTop (Stage d)) else ⊤) = ⊤
  rw [dif_neg absent, WithTop.map_top]

private theorem second_death_second (ε : ℝ) (hε : 0 < ε) (F : Type) [Field F] :
    intervalDeath (edge_reduction (criticalEdgeSecond ε) F) 0
      (vertex_birth (criticalEdgeSecond ε) F 1) = (ε : WithTop ℝ) := by
  classical
  let d := criticalEdgeSecond ε
  let o := edge_reduction d F
  have pivot : ∃ j, LeadingAt (fun i => o.reduction.reduced i j) (vertex_birth d F 1).val :=
    ⟨coordinate d edge_label, second_edge_pivot ε hε F⟩
  have column := nonzero_column_is_edge d (Classical.choose_spec pivot).1
  change WithTop.map (realLevel d)
    (if h : ∃ j, LeadingAt (fun i => o.reduction.reduced i j) (vertex_birth d F 1).val then
      ((enumerateFaces d (Classical.choose h)).grade d : WithTop (Stage d)) else ⊤) = _
  rw [dif_pos pivot, WithTop.map_coe, column]
  change ((ordered_levels d ((enumerateFaces d (coordinate d edge_label)).grade d)).val : WithTop ℝ) = _
  rw [at_coordinate, FaceLabel.grade_level, second_edge_grade ε hε]

private theorem second_birth_first (ε : ℝ) (F : Type) [Field F] :
    intervalBirth (edge_reduction (criticalEdgeSecond ε) F) 0
      (vertex_birth (criticalEdgeSecond ε) F 0) = 0 :=
  (vertex_birth_value (criticalEdgeSecond ε) F 0).trans (by simp [criticalEdgeSecond])

private theorem second_birth_second (ε : ℝ) (F : Type) [Field F] :
    intervalBirth (edge_reduction (criticalEdgeSecond ε) F) 0
      (vertex_birth (criticalEdgeSecond ε) F 1) = ε :=
  (vertex_birth_value (criticalEdgeSecond ε) F 1).trans (by simp [criticalEdgeSecond])

/-- In a legal reduction of the second filtration the pivot row is vertex 1 and its
column is the edge. Their grades coincide, so that pair gives the empty interval.

Math Workspace anchor: h-4bc1c5d9c47eb5fc -/
theorem criticalEdge_second_zero_length_pivot (ε : ℝ) (hε : 0 < ε) (F : Type) [Field F] :
    ∃ (output : (ripsFilteredBoundary (criticalEdgeSecond ε) F).Reduction)
      (b : output.Births 0) (j : FaceIndex (Fin 2)),
      (enumerateFaces (criticalEdgeSecond ε) b.val).val = [1] ∧
      (enumerateFaces (criticalEdgeSecond ε) j).val = [0, 1] ∧
      LeadingAt (fun i => output.reduction.reduced i j) b.val ∧
      (ripsFilteredBoundary (criticalEdgeSecond ε) F).grade b.val =
        (ripsFilteredBoundary (criticalEdgeSecond ε) F).grade j ∧
      intervalBirth output 0 b = ε ∧ intervalDeath output 0 b = (ε : WithTop ℝ) := by
  let d := criticalEdgeSecond ε
  refine ⟨edge_reduction d F, vertex_birth d F 1, coordinate d edge_label, ?_, ?_,
    second_edge_pivot ε hε F, ?_, second_birth_second ε F, second_death_second ε hε F⟩
  · change (enumerateFaces d (coordinate d (vertex_label 1))).val = [1]
    rw [at_coordinate]
    rfl
  · change (enumerateFaces d (coordinate d edge_label)).val = [0, 1]
    rw [at_coordinate]
    rfl
  · change ((enumerateFaces d (coordinate d (vertex_label 1))).grade d).val =
      ((enumerateFaces d (coordinate d edge_label)).grade d).val
    rw [at_coordinate, at_coordinate]
    have same_grade : (vertex_label 1).grade d = edge_label.grade d := by
      apply (ordered_levels d).injective
      apply Subtype.ext
      rw [FaceLabel.grade_level, FaceLabel.grade_level, threshold_vertex, second_edge_grade ε hε]
      simp [d, criticalEdgeSecond]
    rw [same_grade]

private theorem second_witness_barcode (ε : ℝ) (hε : 0 < ε) (F : Type) [Field F] :
    HasMatching (rips_barcode (edge_reduction (criticalEdgeSecond ε) F) 0)
      criticalEdgeInfiniteBarcode 0 := by
  let d := criticalEdgeSecond ε
  let o := edge_reduction d F
  let surviving : RipsBarcodeLabels o 0 :=
    ⟨vertex_birth d F 0, by
      rw [second_death_first ε hε F]
      exact WithTop.coe_lt_top _⟩
  let pairing : PartialMatching (RipsBarcodeLabels o 0) Unit :=
    { pairs := fun i _ => i = surviving
      left_unique := by
        intro _ _ _ first second
        exact first.trans second.symm
      right_unique := by
        intro _ j k _ _
        exact Subsingleton.elim j k }
  refine ⟨pairing, ⟨le_rfl, ?_, ?_, ?_⟩⟩
  · intro i j paired
    change i = surviving at paired
    subst i
    have birth : intervalBirth o 0 (vertex_birth d F 0) = 0 := second_birth_first ε F
    have death : intervalDeath o 0 (vertex_birth d F 0) = ⊤ := second_death_first ε hε F
    change WithTop.recTopCoe (↑|intervalBirth o 0 (vertex_birth d F 0) - 0|)
      (fun _ => ⊤) (intervalDeath o 0 (vertex_birth d F 0)) ≤ (0 : WithTop ℝ)
    simp [birth, death]
  · intro i absent
    rcases vertex_birth_cases d F i.val with first | second
    · exact (absent ⟨(), Subtype.ext first⟩).elim
    · have nonempty := i.property
      change (intervalBirth o 0 i.val : WithTop ℝ) < intervalDeath o 0 i.val at nonempty
      rw [second, second_birth_second ε F, second_death_second ε hε F] at nonempty
      exact (lt_irrefl _ nonempty).elim
  · intro j absent
    exact (absent ⟨surviving, rfl⟩).elim

/-- Every legal reduction of the first actual filtration has the infinite H0 bar
and the bar from zero to twice the perturbation.

Math Workspace anchor: h-4bc1c5d9c47eb5fc -/
theorem criticalEdge_first_h0_matching_zero (ε : ℝ) (hε : 0 < ε)
    (output : (ripsFilteredBoundary (criticalEdgeFirst ε) F).Reduction) :
    HasMatching (rips_barcode output 0)
      (twoPointBarcode (2 * ε) (mul_pos (by norm_num : (0 : ℝ) < 2) hε)) 0 :=
  twoPoint_rips_barcode_matching_zero (2 * ε) (mul_pos (by norm_num) hε) output

/-- Every legal reduction of the second actual filtration has only the infinite
nonempty H0 bar, even though the tied edge column has a finite pivot pair.

Math Workspace anchor: h-4bc1c5d9c47eb5fc -/
theorem criticalEdge_second_h0_matching_zero (ε : ℝ) (hε : 0 < ε)
    (output : (ripsFilteredBoundary (criticalEdgeSecond ε) F).Reduction) :
    HasMatching (rips_barcode output 0) criticalEdgeInfiniteBarcode 0 := by
  let witness := edge_reduction (criticalEdgeSecond ε) F
  have equal := (ripsIntervalDecomposition output 0).symm ≪≫ ripsIntervalDecomposition witness 0
  have zero := intervalIso_hasMatching_zero F equal
  simpa only [zero_add] using zero.trans (second_witness_barcode ε hε F)

end

end MathLibrary.Topology.Persistence.Stability
