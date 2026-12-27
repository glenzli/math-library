import MathLibrary.Topology.PersistenceStability.FixedBoundary
import MathLibrary.Topology.PersistenceStability.AffineOrderSegments
import MathLibrary.Topology.PersistenceStability.BottleneckDistance
import MathLibrary.Topology.RipsStages.TotalBoundary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Barcodes of the two-edge path with interchanged edge grades

Morse theory, Exercise 20.2: the five simplex labels carry the actual signed
boundary, and reading its two distinct pivots in three filtrations gives the
zero-dimensional intervals and the costs of the two matchings.
-/

namespace MathLibrary.Topology.Persistence.Stability

open Matrix BoundaryIntervals PersistenceStability RipsStages SimplicialPrism

noncomputable section

/-- The oriented simplex labels of the path: three vertices and exactly two edges. -/
def gradedPathFaces : Fin 5 → FaceLabel (Fin 3) :=
  ![⟨[0], by decide⟩, ⟨[1], by decide⟩, ⟨[2], by decide⟩, ⟨[0, 1], by decide⟩, ⟨[1, 2], by decide⟩]

theorem gradedPathFaces_injective : Function.Injective gradedPathFaces := by
  intro i j eq
  have words := congrArg Subtype.val eq
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | norm_num [gradedPathFaces, Fin.ext_iff] at words

private def path_matrix (K : Type*) [Ring K] : Matrix (Fin 5) (Fin 5) K :=
  !![0, 0, 0, -1, 0;
     0, 0, 0, 1, -1;
     0, 0, 0, 0, 1;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

private def path_degree (i : Fin 5) : ℕ := if i.val < 3 then 0 else 1

private theorem coefficient_read_word (i : FaceLabel (Fin 3)) (xs : List (Fin 3)) :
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

private theorem path_integer_boundary (i j : Fin 5) :
    totalIntegralMatrix (gradedPathFaces i) (gradedPathFaces j) = path_matrix ℤ i j := by
  rw [totalIntegralMatrix_entry, totalBoundary, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    totalInclude_of, boundary_word, boundaryOn_alternating, ← alternating_map totalRead,
    ← alternating_map (totalCoefficient (gradedPathFaces i))]
  simp only [List.map_map, Function.comp_def, coefficient_read_word]
  fin_cases i <;> fin_cases j <;>
    norm_num [path_matrix, gradedPathFaces, faceWords, alternating] <;> decide

private theorem matrix_support {F : Type} [Field F] {i j : Fin 5}
    (nonzero : path_matrix F i j ≠ 0) : i.val < 3 ∧ 3 ≤ j.val := by
  fin_cases i <;> fin_cases j <;> norm_num [path_matrix] at nonzero <;> decide

/-- The fixed signed boundary of the two-edge path in its five simplex labels. -/
def gradedPathBoundary (F : Type) [Field F] : FixedBoundary (Fin 5) F where
  matrix := path_matrix F
  degree := path_degree
  square_zero := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, path_matrix]
  degree_step := by
    intro i j h
    obtain ⟨hi, hj⟩ := matrix_support h
    simp [path_degree, hi, not_lt.mpr hj]

/-- The signed coefficients of the genuine simplicial boundary on the five path faces.

Math Workspace anchor: h-62f02636caa9adf6 -/
theorem gradedPathBoundary_entry (F : Type) [Field F] (i j : Fin 5) :
    (gradedPathBoundary F).matrix i j = totalFieldMatrix F (gradedPathFaces i) (gradedPathFaces j) := by
  change path_matrix F i j = ((totalIntegralMatrix (gradedPathFaces i) (gradedPathFaces j) : ℤ) : F)
  rw [path_integer_boundary]
  fin_cases i <;> fin_cases j <;> norm_num [path_matrix]

/-- Math Workspace anchor: h-62f02636caa9adf6 -/
theorem gradedPathBoundary_degree (F : Type) [Field F] (i : Fin 5) :
    (gradedPathBoundary F).degree i = (gradedPathFaces i).degree := by
  change path_degree i = (gradedPathFaces i).degree
  fin_cases i <;> decide

/-- All vertices enter at zero. The grades a and b belong to edges 01 and 12.

Math Workspace anchor: h-62f02636caa9adf6 -/
def gradedPathGrades (a b : ℝ) (i : Fin 5) : ℝ :=
  if i.val < 3 then 0 else if i = 3 then a else b

theorem gradedPathGrades_admissible (F : Type) [Field F] (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) : (gradedPathBoundary F).Admissible (gradedPathGrades a b) := by
  intro i j h
  obtain ⟨hi, hj⟩ := matrix_support h
  simp only [gradedPathGrades, if_pos hi, if_neg (not_lt.mpr hj)]
  split
  · exact ha.le
  · exact hb.le

/-- Labels 1 and 2 retain the identities of the death edges 01 and 12. -/
def gradedPathBars (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Fin 3 → Interval :=
  ![⟨0, ⊤, WithTop.coe_lt_top 0⟩,
    ⟨0, (a : WithTop ℝ), WithTop.coe_lt_coe.mpr ha⟩,
    ⟨0, (b : WithTop ℝ), WithTop.coe_lt_coe.mpr hb⟩]

private theorem matrix_first_edge (F : Type) [Field F] (i : Fin 5) :
    path_matrix F i 3 = if i = 0 then -1 else if i = 1 then 1 else 0 := by
  fin_cases i <;> simp [path_matrix, Fin.ext_iff]

private theorem matrix_second_edge (F : Type) [Field F] (i : Fin 5) :
    path_matrix F i 4 = if i = 1 then -1 else if i = 2 then 1 else 0 := by
  fin_cases i <;> simp [path_matrix, Fin.ext_iff]

section Enumeration

variable {F : Type} [Field F] (basis : OrderedBasis (gradedPathBoundary F).matrix)

private abbrev path_in := (gradedPathBoundary F).matrixIn basis

private abbrev position (i : Fin 5) : BasisIndex (Fin 5) := basis.enumerate.symm i

@[simp] private theorem label_at_position (i : Fin 5) : basis.enumerate (position basis i) = i :=
  basis.enumerate.apply_symm_apply i

private theorem position_of_label {r : BasisIndex (Fin 5)} {i : Fin 5} (same : basis.enumerate r = i) :
    r = position basis i :=
  basis.enumerate.injective (same.trans (label_at_position basis i).symm)

private theorem path_in_entry (i j : BasisIndex (Fin 5)) :
    (path_in basis).boundary i j = path_matrix F (basis.enumerate i) (basis.enumerate j) :=
  rfl

private theorem edge_pivot {start finish edge : Fin 5} (ordered : position basis start < position basis finish)
    (column : ∀ i, path_matrix F i edge = if i = start then -1 else if i = finish then 1 else 0) :
    LeadingAt (fun i => (path_in basis).boundary i (position basis edge)) (position basis finish) := by
  constructor
  · change (path_in basis).boundary (position basis finish) (position basis edge) ≠ 0
    have other : finish ≠ start := fun eq => ordered.ne (congrArg (position basis) eq.symm)
    rw [path_in_entry, label_at_position, label_at_position, column, if_neg other, if_pos rfl]
    exact one_ne_zero
  · intro r later
    change (path_in basis).boundary r (position basis edge) = 0
    rw [path_in_entry, label_at_position, column]
    have not_start : basis.enumerate r ≠ start := by
      intro equal
      exact ordered.not_ge ((later.trans_eq (position_of_label basis equal)).le)
    have not_finish : basis.enumerate r ≠ finish := fun equal =>
      later.ne (position_of_label basis equal).symm
    rw [if_neg not_start, if_neg not_finish]

private theorem leading_cases (first : position basis 0 < position basis 1)
    (second : position basis 1 < position basis 2) {j r : BasisIndex (Fin 5)}
    (leading : LeadingAt (fun i => (path_in basis).boundary i j) r) :
    (j = position basis 3 ∧ r = position basis 1) ∨
      (j = position basis 4 ∧ r = position basis 2) := by
  have nonzero : path_matrix F (basis.enumerate r) (basis.enumerate j) ≠ 0 := leading.1
  have lower := (matrix_support nonzero).2
  have upper := (basis.enumerate j).isLt
  have edge : (basis.enumerate j).val = 3 ∨ (basis.enumerate j).val = 4 := by omega
  rcases edge with eq | eq
  · have same := position_of_label basis (Fin.ext eq : basis.enumerate j = 3)
    subst j
    exact Or.inl ⟨rfl, leadingAt_unique leading (edge_pivot basis first (matrix_first_edge F))⟩
  · have same := position_of_label basis (Fin.ext eq : basis.enumerate j = 4)
    subst j
    exact Or.inr ⟨rfl, leadingAt_unique leading (edge_pivot basis second (matrix_second_edge F))⟩

private theorem path_in_already_reduced (first : position basis 0 < position basis 1)
    (second : position basis 1 < position basis 2) :
    ReducedPrefix (path_in basis).boundary (Fintype.card (Fin 5)) := by
  intro j k r _ _ hj hk
  rcases leading_cases basis first second hj with ⟨j_eq, r_first⟩ | ⟨j_eq, r_second⟩
  · rcases leading_cases basis first second hk with ⟨k_eq, _⟩ | ⟨_, r_second⟩
    · exact j_eq.trans k_eq.symm
    · exact ((by decide : (1 : Fin 5) ≠ 2)
        (basis.enumerate.symm.injective (r_first.symm.trans r_second))).elim
  · rcases leading_cases basis first second hk with ⟨_, r_first⟩ | ⟨k_eq, _⟩
    · exact ((by decide : (1 : Fin 5) ≠ 2)
        (basis.enumerate.symm.injective (r_first.symm.trans r_second))).elim
    · exact j_eq.trans k_eq.symm

end Enumeration

private theorem unchanged_of_already_reduced {F : Type} [Field F] {n : ℕ}
    {D : Matrix (Fin n) (Fin n) F} (already : ReducedPrefix D n)
    {last : ℕ} {P R : Matrix (Fin n) (Fin n) F} (trace : ColumnReductionTrace D last P R) :
    R = D := by
  induction trace with
  | start => rfl
  | @cancel P R j k p last ordered earlier leading_j leading_k history ih =>
    rw [ih] at leading_j leading_k
    exact (earlier.ne (already j.isLt k.isLt leading_j leading_k).symm).elim

private def vertex_index (i : Fin 3) : Fin 5 := ⟨i.val, i.isLt.trans (by decide)⟩

private abbrev sorted_basis (F : Type) [Field F] (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :=
  (gradedPathBoundary F).basisAt (gradedPathGrades a b) (gradedPathGrades_admissible F a b ha hb)

private theorem sorted_vertex_order (F : Type) [Field F] (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {i j : Fin 5} (hi : i.val < 3) (hj : j.val < 3) (order : i < j) :
    position (sorted_basis F a b ha hb) i < position (sorted_basis F a b ha hb) j := by
  let basis := sorted_basis F a b ha hb
  let grade := gradedPathGrades a b
  apply (enumerate_by_grade_key_lt_iff path_degree grade _ _).mp
  change grade_order_key path_degree grade (basis.enumerate (position basis i)) <
    grade_order_key path_degree grade (basis.enumerate (position basis j))
  rw [label_at_position, label_at_position]
  have grade_equal : grade i = grade j := by simp [grade, gradedPathGrades, hi, hj]
  have degree_equal : path_degree i = path_degree j := by simp [path_degree, hi, hj]
  exact Prod.Lex.toLex_lt_toLex.mpr
    (Or.inr ⟨grade_equal, Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨degree_equal, order⟩)⟩)

section ActualBarcode

variable {F : Type} [Field F] (a b : ℝ) (ha : 0 < a) (hb : 0 < b)

/-- The barcode obtained by actual filtered homology, via a complete legal reduction. -/
abbrev gradedPathH0 (F : Type) [Field F] (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :=
  (gradedPathBoundary F).barcode (gradedPathGrades a b) (gradedPathGrades_admissible F a b ha hb) 0

variable (output : (path_in (sorted_basis F a b ha hb)).Reduction)

private theorem path_output_unchanged :
    output.reduction.reduced =
      (path_in (sorted_basis F a b ha hb)).boundary :=
  unchanged_of_already_reduced
    (path_in_already_reduced _
      (sorted_vertex_order F a b ha hb (i := 0) (j := 1) (by decide) (by decide) (by decide))
      (sorted_vertex_order F a b ha hb (i := 1) (j := 2) (by decide) (by decide) (by decide)))
    output.reduction.history

private abbrev sorted_grades (F : Type) [Field F] (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :=
  gradedPathGrades a b ∘ (sorted_basis F a b ha hb).enumerate

private def vertex_birth (i : Fin 3) : output.Births 0 :=
  ⟨position (sorted_basis F a b ha hb) (vertex_index i), by
    constructor
    · funext r
      by_contra nonzero
      have entries : path_matrix F ((sorted_basis F a b ha hb).enumerate r) (vertex_index i) ≠ 0 := by
        have eq := path_output_unchanged a b ha hb output
        rw [eq, path_in_entry, label_at_position] at nonzero
        exact nonzero
      exact (Nat.not_le_of_lt i.isLt) (matrix_support entries).2
    · change path_degree ((sorted_basis F a b ha hb).enumerate
        (position (sorted_basis F a b ha hb) (vertex_index i))) = 0
      rw [label_at_position]
      exact if_pos i.isLt⟩

private theorem vertex_birth_value (i : Fin 3) :
    realBirth output (sorted_grades F a b ha hb) 0
      (vertex_birth a b ha hb output i) = 0 := by
  change gradedPathGrades a b ((sorted_basis F a b ha hb).enumerate
    (position (sorted_basis F a b ha hb) (vertex_index i))) = 0
  rw [label_at_position]
  exact if_pos i.isLt

private theorem vertex_zero_unpaired :
    ¬ ∃ j, LeadingAt (fun r => output.reduction.reduced r j)
      (vertex_birth a b ha hb output 0).val := by
  rintro ⟨j, leading⟩
  let basis := sorted_basis F a b ha hb
  change LeadingAt (fun r => output.reduction.reduced r j) (position basis 0) at leading
  rw [path_output_unchanged a b ha hb output] at leading
  have cases := leading_cases basis
    (sorted_vertex_order F a b ha hb (i := 0) (j := 1) (by decide) (by decide) (by decide))
    (sorted_vertex_order F a b ha hb (i := 1) (j := 2) (by decide) (by decide) (by decide)) leading
  rcases cases with ⟨_, eq⟩ | ⟨_, eq⟩
  · exact (by decide : (0 : Fin 5) ≠ 1) (basis.enumerate.symm.injective eq)
  · exact (by decide : (0 : Fin 5) ≠ 2) (basis.enumerate.symm.injective eq)

private theorem vertex_two_pivots :
    LeadingAt (fun r => output.reduction.reduced r
        (position (sorted_basis F a b ha hb) 3)) (vertex_birth a b ha hb output 1).val ∧
      LeadingAt (fun r => output.reduction.reduced r
        (position (sorted_basis F a b ha hb) 4)) (vertex_birth a b ha hb output 2).val := by
  let basis := sorted_basis F a b ha hb
  change LeadingAt (fun r => output.reduction.reduced r (position basis 3)) (position basis 1) ∧
    LeadingAt (fun r => output.reduction.reduced r (position basis 4)) (position basis 2)
  rw [path_output_unchanged a b ha hb output]
  exact ⟨edge_pivot basis
      (sorted_vertex_order F a b ha hb (i := 0) (j := 1) (by decide) (by decide) (by decide))
      (matrix_first_edge F),
    edge_pivot basis
      (sorted_vertex_order F a b ha hb (i := 1) (j := 2) (by decide) (by decide) (by decide))
      (matrix_second_edge F)⟩

private theorem vertex_zero_death :
    realDeath output (sorted_grades F a b ha hb) 0
      (vertex_birth a b ha hb output 0) = ⊤ := by
  classical
  unfold realDeath
  exact dif_neg (vertex_zero_unpaired a b ha hb output)

private theorem death_at_edge (i : Fin 3) (j : Fin 5)
    (pivot : LeadingAt (fun r => output.reduction.reduced r
      (position (sorted_basis F a b ha hb) j)) (vertex_birth a b ha hb output i).val) :
    realDeath output (sorted_grades F a b ha hb) 0
      (vertex_birth a b ha hb output i) = (gradedPathGrades a b j : WithTop ℝ) := by
  classical
  have paired : ∃ k, LeadingAt (fun r => output.reduction.reduced r k)
      (vertex_birth a b ha hb output i).val := ⟨_, pivot⟩
  have chosen := output.distinct (Classical.choose_spec paired) pivot
  change (if h : ∃ k, LeadingAt (fun r => output.reduction.reduced r k)
        (vertex_birth a b ha hb output i).val
    then (sorted_grades F a b ha hb (Classical.choose h) : WithTop ℝ) else ⊤) = _
  rw [dif_pos paired, chosen]
  change (gradedPathGrades a b ((sorted_basis F a b ha hb).enumerate
    (position (sorted_basis F a b ha hb) j)) : WithTop ℝ) = _
  rw [label_at_position]

private theorem vertex_one_death :
    realDeath output (sorted_grades F a b ha hb) 0
      (vertex_birth a b ha hb output 1) = (a : WithTop ℝ) :=
  death_at_edge a b ha hb output 1 3 (vertex_two_pivots a b ha hb output).1

private theorem vertex_two_death :
    realDeath output (sorted_grades F a b ha hb) 0
      (vertex_birth a b ha hb output 2) = (b : WithTop ℝ) :=
  death_at_edge a b ha hb output 2 4 (vertex_two_pivots a b ha hb output).2

private abbrev Labels {F : Type} [Field F] (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (output : (path_in (sorted_basis F a b ha hb)).Reduction) :=
  NonemptyLabels (realBirth output (sorted_grades F a b ha hb) 0)
    (realDeath output (sorted_grades F a b ha hb) 0)

private def vertex_label (i : Fin 3) : Labels a b ha hb output :=
  ⟨vertex_birth a b ha hb output i, by
    rw [vertex_birth_value]
    fin_cases i
    · change ((0 : ℝ) : WithTop ℝ) < realDeath output
        (sorted_grades F a b ha hb) 0 (vertex_birth a b ha hb output 0)
      rw [vertex_zero_death]
      exact WithTop.coe_lt_top 0
    · change ((0 : ℝ) : WithTop ℝ) < realDeath output
        (sorted_grades F a b ha hb) 0 (vertex_birth a b ha hb output 1)
      rw [vertex_one_death]
      exact WithTop.coe_lt_coe.mpr ha
    · change ((0 : ℝ) : WithTop ℝ) < realDeath output
        (sorted_grades F a b ha hb) 0 (vertex_birth a b ha hb output 2)
      rw [vertex_two_death]
      exact WithTop.coe_lt_coe.mpr hb⟩

private def vertex_labels : Fin 3 ≃ Labels a b ha hb output :=
  Equiv.ofBijective (vertex_label a b ha hb output) ⟨by
    intro i j equal
    have indices := congrArg (fun label => label.val.val) equal
    exact Fin.ext (congrArg (Fin.val (n := 5)) ((sorted_basis F a b ha hb).enumerate.symm.injective indices)),
  by
    intro label
    let basis := sorted_basis F a b ha hb
    have degree : path_degree (basis.enumerate label.val.val) = 0 := label.val.property.2
    have vertex : (basis.enumerate label.val.val).val < 3 := by
      by_contra other
      simp [path_degree, other] at degree
    let i : Fin 3 := ⟨(basis.enumerate label.val.val).val, vertex⟩
    have physical : basis.enumerate label.val.val = vertex_index i := Fin.ext rfl
    exact ⟨i, Subtype.ext (Subtype.ext (position_of_label basis physical).symm)⟩⟩

private theorem interval_eq_of_endpoints {A B : Interval}
    (birth : A.birth = B.birth) (death : A.death = B.death) : A = B := by
  cases A
  cases B
  cases birth
  cases death
  rfl

private theorem vertex_interval (i : Fin 3) :
    realBarcode output (sorted_grades F a b ha hb) 0 (vertex_labels a b ha hb output i) =
      gradedPathBars a b ha hb i := by
  fin_cases i
  · exact interval_eq_of_endpoints (vertex_birth_value a b ha hb output 0)
      (vertex_zero_death a b ha hb output)
  · exact interval_eq_of_endpoints (vertex_birth_value a b ha hb output 1)
      (vertex_one_death a b ha hb output)
  · exact interval_eq_of_endpoints (vertex_birth_value a b ha hb output 2)
      (vertex_two_death a b ha hb output)

/-- Number the actual retained H0 intervals by the survivor and by their two death edges. -/
def gradedPathH0Labels (F : Type) [Field F] (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Fin 3 ≃ (gradedPathBoundary F).BarcodeLabels (gradedPathGrades a b)
      (gradedPathGrades_admissible F a b ha hb) 0 :=
  vertex_labels a b ha hb ((gradedPathBoundary F).reductionIn (sorted_basis F a b ha hb))

/-- Math Workspace anchor: h-62f02636caa9adf6 -/
theorem gradedPath_h0_interval (F : Type) [Field F] (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (i : Fin 3) :
    gradedPathH0 F a b ha hb (gradedPathH0Labels F a b ha hb i) = gradedPathBars a b ha hb i :=
  vertex_interval a b ha hb ((gradedPathBoundary F).reductionIn (sorted_basis F a b ha hb)) i

end ActualBarcode

private def matching_from_equiv {ι κ : Type*} (e : ι ≃ κ) : PartialMatching ι κ where
  pairs i j := e i = j
  left_unique := by
    intro _ _ _ first second
    exact e.injective (first.trans second.symm)
  right_unique := by
    intro _ _ _ first second
    exact first.symm.trans second

private theorem zero_matching_of_label_preservation {ι κ : Type*} {A : ι → Interval} {B : κ → Interval}
    (e : ι ≃ κ) (preserves : ∀ i, A i = B (e i)) : HasMatching A B 0 := by
  refine ⟨matching_from_equiv e, ⟨le_rfl, ?_, ?_, ?_⟩⟩
  · intro i j pair
    change e i = j at pair
    subst j
    rw [preserves i]
    cases death : (B (e i)).death using WithTop.recTopCoe <;> simp [Interval.pairCost, death]
  · intro i none
    exact (none ⟨e i, rfl⟩).elim
  · intro j none
    exact (none ⟨e.symm j, e.apply_symm_apply j⟩).elim

/-- The actual H0 barcode records the infinite component and the two physical
death edges, even when the two edge grades coincide.

Math Workspace anchor: h-62f02636caa9adf6 -/
theorem gradedPath_h0_reduction_matching_zero (F : Type) [Field F] (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (output : ((gradedPathBoundary F).matrixIn ((gradedPathBoundary F).basisAt (gradedPathGrades a b)
      (gradedPathGrades_admissible F a b ha hb))).Reduction) :
    HasMatching (realBarcode output (gradedPathGrades a b ∘ ((gradedPathBoundary F).basisAt
      (gradedPathGrades a b) (gradedPathGrades_admissible F a b ha hb)).enumerate) 0)
      (gradedPathBars a b ha hb) 0 := by
  have matched := zero_matching_of_label_preservation (vertex_labels a b ha hb output)
    (fun i => (vertex_interval a b ha hb output i).symm)
  exact matched.symm

theorem gradedPath_h0_matching_zero (F : Type) [Field F] (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasMatching (gradedPathH0 F a b ha hb) (gradedPathBars a b ha hb) 0 :=
  gradedPath_h0_reduction_matching_zero F a b ha hb
    ((gradedPathBoundary F).reductionIn (sorted_basis F a b ha hb))

/-- Math Workspace anchor: h-62f02636caa9adf6 -/
theorem gradedPath_midpoint :
    affine_grade (gradedPathGrades 1 2) (gradedPathGrades 2 1) (1 / 2) =
      gradedPathGrades (3 / 2) (3 / 2) := by
  funext i
  fin_cases i <;> norm_num [affine_grade, gradedPathGrades, Fin.ext_iff]

/-- At the halfway filtration the two finite bars are retained as distinct
    labels 1 and 2, both with death exactly 3/2.

Math Workspace anchor: h-62f02636caa9adf6 -/
theorem gradedPath_midpoint_matching_zero (F : Type) [Field F] :
    HasMatching (gradedPathH0 F (3 / 2) (3 / 2) (by norm_num) (by norm_num))
      (gradedPathBars (3 / 2) (3 / 2) (by norm_num) (by norm_num)) 0 :=
  gradedPath_h0_matching_zero F _ _ _ _

private theorem swap_edges_matching :
    HasMatching (gradedPathBars 1 2 (by norm_num) (by norm_num))
      (gradedPathBars 2 1 (by norm_num) (by norm_num)) 0 := by
  apply zero_matching_of_label_preservation (Equiv.swap 1 2)
  intro i
  fin_cases i <;> rfl

/-- The earlier-death bar at either endpoint can match the earlier-death bar at
the other endpoint, regardless of the names of their death edges.

Math Workspace anchor: h-62f02636caa9adf6 -/
theorem gradedPath_endpoint_bottleneck_zero (F : Type) [Field F] :
    bottleneck (gradedPathH0 F 1 2 (by norm_num) (by norm_num))
      (gradedPathH0 F 2 1 (by norm_num) (by norm_num)) = 0 := by
  have first := gradedPath_h0_matching_zero F 1 2 (by norm_num) (by norm_num)
  have second := gradedPath_h0_matching_zero F 2 1 (by norm_num) (by norm_num)
  have whole := (first.trans swap_edges_matching).trans second.symm
  have zero : HasMatching (gradedPathH0 F 1 2 (by norm_num) (by norm_num))
      (gradedPathH0 F 2 1 (by norm_num) (by norm_num)) 0 := by
    simpa only [zero_add] using whole
  apply le_antisymm _ (bottleneck_nonneg _ _)
  simpa only [WithTop.coe_zero] using (bottleneck_le_iff _ _ 0).mpr zero

/-- Match actual H0 intervals by retaining each physical death edge
    and the surviving component.

Math Workspace anchor: h-62f02636caa9adf6 -/
def gradedPathSameDeathEdgeMatching (F : Type) [Field F] :
    PartialMatching ((gradedPathBoundary F).BarcodeLabels (gradedPathGrades 1 2)
      (gradedPathGrades_admissible F 1 2 (by norm_num) (by norm_num)) 0)
      ((gradedPathBoundary F).BarcodeLabels (gradedPathGrades 2 1)
        (gradedPathGrades_admissible F 2 1 (by norm_num) (by norm_num)) 0) :=
  matching_from_equiv ((gradedPathH0Labels F 1 2 (by norm_num) (by norm_num)).symm.trans
    (gradedPathH0Labels F 2 1 (by norm_num) (by norm_num)))

private theorem same_edge_pair_cost (i : Fin 3) :
    (gradedPathBars 1 2 (by norm_num) (by norm_num) i).pairCost
      (gradedPathBars 2 1 (by norm_num) (by norm_num) i) =
      ((if i = 0 then 0 else 1 : ℝ) : WithTop ℝ) := by
  fin_cases i
  · change ((|(0 : ℝ) - 0| : ℝ) : WithTop ℝ) = ↑(if (0 : Fin 3) = 0 then 0 else 1)
    norm_num
  · change ((max |(0 : ℝ) - 0| |1 - 2| : ℝ) : WithTop ℝ) = ↑(if (1 : Fin 3) = 0 then 0 else 1)
    norm_num [Fin.ext_iff]
  · change ((max |(0 : ℝ) - 0| |2 - 1| : ℝ) : WithTop ℝ) = ↑(if (2 : Fin 3) = 0 then 0 else 1)
    norm_num [Fin.ext_iff]

/-- Keeping the death edge in both endpoint filtrations costs one.

Math Workspace anchor: h-62f02636caa9adf6 -/
theorem gradedPath_same_death_edge_cost (F : Type) [Field F] :
    (gradedPathSameDeathEdgeMatching F).totalCost (gradedPathH0 F 1 2 (by norm_num) (by norm_num))
      (gradedPathH0 F 2 1 (by norm_num) (by norm_num)) = ((1 : ℝ) : WithTop ℝ) := by
  let A := gradedPathH0 F 1 2 (by norm_num) (by norm_num)
  let B := gradedPathH0 F 2 1 (by norm_num) (by norm_num)
  let l := gradedPathH0Labels F 1 2 (by norm_num) (by norm_num)
  let r := gradedPathH0Labels F 2 1 (by norm_num) (by norm_num)
  let e := l.symm.trans r
  let M := gradedPathSameDeathEdgeMatching F
  have pair_cost (i : Fin 3) :
      (A (l i)).pairCost (B (r i)) = ((if i = 0 then 0 else 1 : ℝ) : WithTop ℝ) := by
    change (gradedPathH0 F 1 2 _ _ (gradedPathH0Labels F 1 2 _ _ i)).pairCost
      (gradedPathH0 F 2 1 _ _ (gradedPathH0Labels F 2 1 _ _ i)) = _
    rw [gradedPath_h0_interval, gradedPath_h0_interval, same_edge_pair_cost]
  have upper : M.WithinBudget A B 1 := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · intro x y eq
      change e x = y at eq
      subst y
      obtain ⟨i, rfl⟩ := l.surjective x
      have transport : e (l i) = r i := by
        change r (l.symm (l i)) = r i
        rw [Equiv.symm_apply_apply]
      rw [transport, pair_cost]
      exact WithTop.coe_le_coe.mpr (by split <;> norm_num)
    · intro x absent
      exact (absent ⟨e x, rfl⟩).elim
    · intro y absent
      exact (absent ⟨e.symm y, e.apply_symm_apply y⟩).elim
  change M.totalCost A B = _
  apply le_antisymm ((M.totalCost_le_iff A B 1).mpr upper)
  cases cost : M.totalCost A B using WithTop.recTopCoe with
  | top => exact le_top
  | coe bound =>
      have matching := (M.totalCost_le_iff A B bound).mp cost.le
      have same : M.pairs (l 1) (r 1) := by
        change r (l.symm (l 1)) = r 1
        rw [Equiv.symm_apply_apply]
      simpa only [pair_cost, if_neg (by decide : (1 : Fin 3) ≠ 0)] using matching.matched same

end

end MathLibrary.Topology.Persistence.Stability
