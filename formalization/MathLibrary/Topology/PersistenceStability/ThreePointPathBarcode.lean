import MathLibrary.Topology.PersistenceStability.RipsFixedBoundary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The ordinary zero-dimensional barcode of the three-point path

In filtration order the two adjacent edges have the second and third vertices
as their pivots. The sum of the three vertex coordinates vanishes on every
boundary column, so the first vertex cannot be a pivot.
-/

namespace MathLibrary.Topology.Persistence.Stability

open Matrix BoundaryIntervals PersistenceStability RipsStages SimplicialPrism

noncomputable section

/-- Ambient line distances for the points 0, 1 and 2.

Math Workspace anchor: h-09a075916603b7f2 -/
def threePointPathDist (i j : Fin 3) : ℝ := |(i.val : ℝ) - (j.val : ℝ)|

/-- The infinite interval followed by two separate copies of [0, 1).

Math Workspace anchor: h-09a075916603b7f2 -/
def threePointPathBarcode : Fin 3 → Interval :=
  ![⟨0, ⊤, WithTop.coe_lt_top 0⟩,
    ⟨0, ((1 : ℝ) : WithTop ℝ), WithTop.coe_lt_coe.mpr zero_lt_one⟩,
    ⟨0, ((1 : ℝ) : WithTop ℝ), WithTop.coe_lt_coe.mpr zero_lt_one⟩]

private def faces : Fin 7 → FaceLabel (Fin 3) :=
  ![⟨[0], by decide⟩, ⟨[1], by decide⟩, ⟨[2], by decide⟩,
    ⟨[0, 1], by decide⟩, ⟨[1, 2], by decide⟩, ⟨[0, 2], by decide⟩,
    ⟨[0, 1, 2], by decide⟩]

private def vertex_sets (i : Fin 7) : {s : Finset (Fin 3) // s.Nonempty} :=
  ⟨(faces i).vertices, (faces i).vertices_nonempty⟩

private theorem vertex_sets_bijective : Function.Bijective vertex_sets := by
  constructor
  · decide
  · decide

private def face_equiv : Fin 7 ≃ FaceLabel (Fin 3) :=
  Equiv.ofBijective faces ⟨by
    intro i j equal
    exact vertex_sets_bijective.1 (congrArg FaceLabel.vertices_equiv equal),
  by
    intro face
    obtain ⟨i, hi⟩ := vertex_sets_bijective.2 (FaceLabel.vertices_equiv face)
    exact ⟨i, FaceLabel.vertices_equiv.injective hi⟩⟩

private def face_degree (i : Fin 7) : ℕ :=
  if i.val < 3 then 0 else if i.val < 6 then 1 else 2

private def face_grade (i : Fin 7) : ℝ :=
  if i.val < 3 then 0 else if i.val < 5 then 1 else 2

private theorem face_degree_eq (i : Fin 7) : face_degree i = (face_equiv i).degree := by
  fin_cases i <;> rfl

private theorem face_grade_monotone : Monotone face_grade := by
  intro i j ordered
  change i.val ≤ j.val at ordered
  fin_cases i <;> fin_cases j <;> norm_num at ordered <;> norm_num [face_grade]

private def low_vertex : Fin 7 → Fin 3 := ![0, 1, 2, 0, 1, 0, 0]

private def high_vertex : Fin 7 → Fin 3 := ![0, 1, 2, 1, 2, 2, 2]

private theorem face_grade_eq (i : Fin 7) :
    face_grade i = FaceLabel.threshold threePointPathDist (face_equiv i) := by
  apply le_antisymm
  · have lower_mem : low_vertex i ∈ (face_equiv i).vertices := by fin_cases i <;> decide
    have upper_mem : high_vertex i ∈ (face_equiv i).vertices := by fin_cases i <;> decide
    have attained : threePointPathDist (low_vertex i) (high_vertex i) = face_grade i := by
      fin_cases i <;> norm_num [threePointPathDist, low_vertex, high_vertex, face_grade]
    rw [← attained]
    exact (FaceLabel.threshold_le_iff threePointPathDist (face_equiv i) _).mp le_rfl
      _ lower_mem _ upper_mem
  · apply (FaceLabel.threshold_le_iff threePointPathDist (face_equiv i) _).mpr
    intro x hx y hy
    change x ∈ (faces i).vertices at hx
    change y ∈ (faces i).vertices at hy
    fin_cases i <;> fin_cases x <;> fin_cases y <;>
      norm_num [faces, FaceLabel.vertices] at hx <;>
      norm_num [faces, FaceLabel.vertices] at hy <;>
      norm_num [threePointPathDist, face_grade] <;> omega

/-- The ordinary signed boundary in the vertex, short-edge, long-edge, triangle order. -/
private def path_matrix (K : Type*) [Ring K] : Matrix (Fin 7) (Fin 7) K :=
  !![0, 0, 0, -1, 0, -1, 0;
     0, 0, 0, 1, -1, 0, 0;
     0, 0, 0, 0, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 0, 0, 0]

private theorem coefficient_of_read_word (i : FaceLabel (Fin 3)) (xs : List (Fin 3)) :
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

private theorem integral_entries (i j : Fin 7) :
    totalIntegralMatrix (face_equiv i) (face_equiv j) = path_matrix ℤ i j := by
  rw [totalIntegralMatrix_entry, totalBoundary, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    totalInclude_of, boundary_word, boundaryOn_alternating, ← alternating_map totalRead,
    ← alternating_map (totalCoefficient (face_equiv i))]
  simp only [List.map_map, Function.comp_def, coefficient_of_read_word]
  change alternating ((faceWords (faces j).val).map (fun xs => if xs = (faces i).val then 1 else 0)) = _
  fin_cases i <;> fin_cases j <;> norm_num [path_matrix, faces, faceWords, alternating] <;> decide

private theorem field_entries (F : Type) [Field F] (i j : Fin 7) :
    totalFieldMatrix F (face_equiv i) (face_equiv j) = path_matrix F i j := by
  change ((totalIntegralMatrix (face_equiv i) (face_equiv j) : ℤ) : F) = _
  rw [integral_entries]
  fin_cases i <;> fin_cases j <;> norm_num [path_matrix]

private def path_boundary (F : Type) [Field F] : FilteredBoundary F 7 where
  boundary := path_matrix F
  degree := face_degree
  grade := fun _ => 0
  square_zero := by
    let reorder := Matrix.reindexAlgEquiv F F face_equiv.symm
    have boundary : path_matrix F = reorder (totalFieldMatrix F) := by
      ext i j
      exact (field_entries F i j).symm
    rw [boundary, ← map_mul, totalFieldMatrix_squared, map_zero]
  boundary_degree := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [path_matrix] at h <;> norm_num [face_degree]
  boundary_upper := by
    intro i j h
    change j.val ≤ i.val at h
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [path_matrix]
  monotone_grade := fun _ _ _ => le_rfl

private theorem sum_seven {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  simp [Fin.sum_univ_succ]

private theorem row_one_mul {F : Type} [Field F] (P : Matrix (Fin 7) (Fin 7) F) (j : Fin 7) :
    (path_matrix F * P) 1 j = P 3 j - P 4 j := by
  rw [Matrix.mul_apply, sum_seven]
  simp [path_matrix, sub_eq_add_neg]

private theorem row_two_mul {F : Type} [Field F] (P : Matrix (Fin 7) (Fin 7) F) (j : Fin 7) :
    (path_matrix F * P) 2 j = P 4 j + P 5 j := by
  rw [Matrix.mul_apply, sum_seven]
  simp [path_matrix]

private theorem vertex_row_sum {F : Type} [Field F] (j : Fin 7) :
    path_matrix F 0 j + path_matrix F 1 j + path_matrix F 2 j = 0 := by
  fin_cases j <;> simp [path_matrix]

variable {F : Type} [Field F] (output : (path_boundary F).Reduction)

private def vertex_index (i : Fin 3) : Fin 7 := ⟨i.val, i.isLt.trans (by decide)⟩

private theorem vertex_column_zero (i : Fin 3) (r : Fin 7) :
    output.reduction.reduced r (vertex_index i) = 0 := by
  by_contra h
  have step := output.reduction.reduced_degree r (vertex_index i) h
  change face_degree (vertex_index i) = face_degree r + 1 at step
  have zero_degree : face_degree (vertex_index i) = 0 := if_pos i.isLt
  rw [zero_degree] at step
  omega

private theorem positive_row_zero_of_edge {r j : Fin 7}
    (hr : 3 ≤ r.val) (hj : face_degree j = 1) : output.reduction.reduced r j = 0 := by
  by_contra h
  have step := output.reduction.reduced_degree r j h
  change face_degree j = face_degree r + 1 at step
  have positive : 0 < face_degree r := by
    unfold face_degree
    rw [if_neg (not_lt.mpr hr)]
    split <;> decide
  omega

private theorem first_short_edge_leading :
    LeadingAt (fun i => output.reduction.reduced i 3) 1 := by
  constructor
  · rw [output.reduction.formula]
    change (path_matrix F * output.reduction.basis) 1 3 ≠ 0
    rw [row_one_mul, output.reduction.diag, output.reduction.upper _ _ (by decide : (3 : Fin 7) < 4), sub_zero]
    exact one_ne_zero
  · intro r later
    by_cases middle : r = 2
    · subst r
      rw [output.reduction.formula]
      change (path_matrix F * output.reduction.basis) 2 3 = 0
      rw [row_two_mul, output.reduction.upper _ _ (by decide : (3 : Fin 7) < 4),
        output.reduction.upper _ _ (by decide : (3 : Fin 7) < 5), add_zero]
    · have different : r.val ≠ 2 := fun h => middle (Fin.ext h)
      change 1 < r.val at later
      exact positive_row_zero_of_edge output (by omega) (by decide)

private theorem second_short_edge_leading :
    LeadingAt (fun i => output.reduction.reduced i 4) 2 := by
  constructor
  · rw [output.reduction.formula]
    change (path_matrix F * output.reduction.basis) 2 4 ≠ 0
    rw [row_two_mul, output.reduction.diag, output.reduction.upper _ _ (by decide : (4 : Fin 7) < 5), add_zero]
    exact one_ne_zero
  · intro r later
    change 2 < r.val at later
    exact positive_row_zero_of_edge output (by omega) (by decide)

private theorem first_vertex_unpaired (j : Fin 7) :
    ¬ LeadingAt (fun r => output.reduction.reduced r j) 0 := by
  intro lead
  have row_sum : output.reduction.reduced 0 j + output.reduction.reduced 1 j +
      output.reduction.reduced 2 j = 0 := by
    rw [output.reduction.formula]
    change (path_matrix F * output.reduction.basis) 0 j +
      (path_matrix F * output.reduction.basis) 1 j +
      (path_matrix F * output.reduction.basis) 2 j = 0
    simp only [Matrix.mul_apply, ← Finset.sum_add_distrib, ← add_mul, vertex_row_sum, zero_mul,
      Finset.sum_const_zero]
  have vertex_one : output.reduction.reduced 1 j = 0 := lead.2 1 (by decide)
  have vertex_two : output.reduction.reduced 2 j = 0 := lead.2 2 (by decide)
  rw [vertex_one, vertex_two, add_zero, add_zero] at row_sum
  exact lead.1 row_sum

private def vertex_birth (i : Fin 3) : output.Births 0 :=
  ⟨vertex_index i, funext (vertex_column_zero output i), by
    change face_degree (vertex_index i) = 0
    exact if_pos i.isLt⟩

private theorem vertex_birth_value (i : Fin 3) :
    realBirth output face_grade 0 (vertex_birth output i) = 0 :=
  if_pos i.isLt

private theorem death_zero :
    realDeath output face_grade 0 (vertex_birth output 0) = ⊤ := by
  classical
  have none : ¬ ∃ j, LeadingAt (fun r => output.reduction.reduced r j) 0 :=
    fun ⟨j, leading⟩ => first_vertex_unpaired output j leading
  exact dif_neg none

private theorem death_at_pivot (i : Fin 3) (j : Fin 7)
    (leading : LeadingAt (fun r => output.reduction.reduced r j) (vertex_index i)) :
    realDeath output face_grade 0 (vertex_birth output i) = (face_grade j : WithTop ℝ) := by
  classical
  have pivot : ∃ j, LeadingAt (fun r => output.reduction.reduced r j) (vertex_index i) := ⟨j, leading⟩
  have chosen := output.distinct (Classical.choose_spec pivot) leading
  change (if h : ∃ j, LeadingAt (fun r => output.reduction.reduced r j) (vertex_index i) then
    (face_grade (Classical.choose h) : WithTop ℝ) else ⊤) = _
  rw [dif_pos pivot, chosen]

private theorem death_one :
    realDeath output face_grade 0 (vertex_birth output 1) = ((1 : ℝ) : WithTop ℝ) :=
  death_at_pivot output 1 3 (first_short_edge_leading output)

private theorem death_two :
    realDeath output face_grade 0 (vertex_birth output 2) = ((1 : ℝ) : WithTop ℝ) :=
  death_at_pivot output 2 4 (second_short_edge_leading output)

private abbrev Labels :=
  NonemptyLabels (realBirth output face_grade 0) (realDeath output face_grade 0)

private def vertex_label (i : Fin 3) : Labels output :=
  ⟨vertex_birth output i, by
    rw [vertex_birth_value]
    fin_cases i
    · change ((0 : ℝ) : WithTop ℝ) < realDeath output face_grade 0 (vertex_birth output 0)
      rw [death_zero]
      exact WithTop.coe_lt_top 0
    · change ((0 : ℝ) : WithTop ℝ) < realDeath output face_grade 0 (vertex_birth output 1)
      rw [death_one]
      exact WithTop.coe_lt_coe.mpr zero_lt_one
    · change ((0 : ℝ) : WithTop ℝ) < realDeath output face_grade 0 (vertex_birth output 2)
      rw [death_two]
      exact WithTop.coe_lt_coe.mpr zero_lt_one⟩

private def labels_equiv : Fin 3 ≃ Labels output :=
  Equiv.ofBijective (vertex_label output) ⟨by
    intro i j equal
    exact Fin.ext (congrArg (fun label => label.val.val.val) equal),
  by
    intro label
    have degree_zero : face_degree label.val.val = 0 := label.val.property.2
    have vertex : label.val.val.val < 3 := by
      by_contra h
      unfold face_degree at degree_zero
      rw [if_neg h] at degree_zero
      split at degree_zero <;> omega
    refine ⟨⟨label.val.val.val, vertex⟩, ?_⟩
    exact Subtype.ext (Subtype.ext (Fin.ext rfl))⟩

private theorem interval_eq_of_endpoints {A B : Interval}
    (birth : A.birth = B.birth) (death : A.death = B.death) : A = B := by
  cases A
  cases B
  cases birth
  cases death
  rfl

private theorem vertex_interval_eq (i : Fin 3) :
    realBarcode output face_grade 0 (labels_equiv output i) = threePointPathBarcode i := by
  fin_cases i
  · exact interval_eq_of_endpoints (vertex_birth_value output 0) (death_zero output)
  · exact interval_eq_of_endpoints (vertex_birth_value output 1) (death_one output)
  · exact interval_eq_of_endpoints (vertex_birth_value output 2) (death_two output)

private theorem path_matrix_matching_zero :
    HasMatching (realBarcode output face_grade 0) threePointPathBarcode 0 := by
  let labels := labels_equiv output
  let matching : PartialMatching (Labels output) (Fin 3) :=
    { pairs := fun i j => i = labels j
      left_unique := by
        intro _ _ _ h h'
        exact h.trans h'.symm
      right_unique := by
        intro _ _ _ h h'
        exact labels.injective (h.symm.trans h') }
  refine ⟨matching, ⟨le_rfl, ?_, ?_, ?_⟩⟩
  · intro i j paired
    change i = labels j at paired
    subst i
    rw [vertex_interval_eq]
    cases death : (threePointPathBarcode j).death using WithTop.recTopCoe <;>
      simp [Interval.pairCost, death]
  · intro i absent
    exact (absent ⟨labels.symm i, (labels.apply_symm_apply i).symm⟩).elim
  · intro j absent
    exact (absent ⟨labels j, rfl⟩).elim

private theorem matching_of_reindexing {n m : ℕ}
    {C : FilteredBoundary F n} {D : FilteredBoundary F m} {f : Fin n → ℝ} {g : Fin m → ℝ}
    (source : Fin m ≃ Fin n) (degree : ∀ i, D.degree i = C.degree (source i))
    (boundary : ∀ i j, D.boundary i j = C.boundary (source i) (source j))
    (grade : ∀ i, g i = f (source i)) (hf : Monotone f) (hg : Monotone g)
    (left : C.Reduction) (right : D.Reduction) (k : ℕ) :
    HasMatching (realBarcode left f k) (realBarcode right g k) 0 := by
  have size : m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr source
  subst m
  exact (CoordinateChange.mk source degree boundary grade).reduction_hasMatching_zero hf hg left right k

/-- The three points 0, 1 and 2 on the line have one infinite and two unit-length
ordinary H0 intervals, independently of the legal Rips reduction used to read them.

Math Workspace anchor: h-09a075916603b7f2 -/
theorem threePoint_path_rips_barcode_matching_zero
    (output : (ripsFilteredBoundary threePointPathDist F).Reduction) :
    HasMatching (rips_barcode output 0) threePointPathBarcode 0 := by
  let P := rips_fixed_boundary (Fin 3) F
  let grade := FaceLabel.threshold threePointPathDist
  let valid := rips_threshold_admissible threePointPathDist F
  let basis := P.basisAt grade valid
  let source := face_equiv.trans basis.enumerate.symm
  let explicit := (path_boundary F).chooseReduction
  have first := rips_barcode_hasMatching_zero threePointPathDist F output 0
  have second : HasMatching (P.barcode grade valid 0) (realBarcode explicit face_grade 0) 0 := by
    apply matching_of_reindexing source _ _ _ (P.basisAt_monotone grade valid) face_grade_monotone
    · intro i
      change face_degree i = (basis.enumerate (basis.enumerate.symm (face_equiv i))).degree
      rw [Equiv.apply_symm_apply]
      exact face_degree_eq i
    · intro i j
      change path_matrix F i j =
        totalFieldMatrix F (basis.enumerate (basis.enumerate.symm (face_equiv i)))
          (basis.enumerate (basis.enumerate.symm (face_equiv j)))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact (field_entries F i j).symm
    · intro i
      change face_grade i = grade (basis.enumerate (basis.enumerate.symm (face_equiv i)))
      rw [Equiv.apply_symm_apply]
      exact face_grade_eq i
  simpa only [zero_add] using (first.trans second).trans (path_matrix_matching_zero explicit)

end

end MathLibrary.Topology.Persistence.Stability
