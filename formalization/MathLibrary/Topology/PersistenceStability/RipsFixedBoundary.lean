import MathLibrary.Topology.PersistenceStability.FixedBoundary
import MathLibrary.Topology.RipsStages.RipsIntervalEndpoints
import Mathlib.Data.List.Lex

/-!
# The real Rips barcode on the fixed simplex boundary

The finite-stage Rips reduction and the fixed boundary both use the same
simplicial differential. This comparison reads the finite-stage endpoints
at their actual face thresholds before changing the order of coordinates.
-/

namespace MathLibrary.Topology.Persistence.Stability

open BoundaryIntervals PersistenceStability RipsStages SimplicialPrism

universe u

noncomputable section

/-- The nonnegative simplicial chain boundary on all nonempty faces of the vertex set.

Math Workspace anchor: h-bb3ad69c1d2cc6dd -/
def rips_fixed_boundary (V : Type u) [LinearOrder V] [Fintype V]
    (F : Type u) [Field F] : FixedBoundary (FaceLabel V) F where
  matrix := totalFieldMatrix F
  degree := FaceLabel.degree
  square_zero := totalFieldMatrix_squared F
  degree_step i j hij :=
    (FaceLabel.degree_succ_of_length
      (faceWords_sublist_length (totalFieldMatrix_nonzero_face F i j hij)).2).symm

variable {V : Type u} [LinearOrder V] [Fintype V]

/-- The actual first real threshold of a face is nondecreasing under face inclusion.

Math Workspace anchor: h-bb3ad69c1d2cc6dd -/
theorem rips_threshold_admissible (d : V → V → ℝ) (F : Type u) [Field F] :
    (rips_fixed_boundary V F).Admissible (FaceLabel.threshold d) := by
  intro i j hij
  have sublist :=
    (faceWords_sublist_length (totalFieldMatrix_nonzero_face F i j hij)).1
  exact FaceLabel.threshold_le_of_vertices_subset d (FaceLabel.vertices_subset_of_sublist sublist)

/-- Reuse the enumeration already used by the finite-stage Rips matrix. -/
def rips_ordered_basis (d : V → V → ℝ) (F : Type u) [Field F] :
    OrderedBasis (rips_fixed_boundary V F).matrix where
  enumerate := enumerateFaces d
  nonzero_lt := by
    intro i j hij
    change (ripsFilteredBoundary d F).boundary i j ≠ 0 at hij
    exact lt_of_not_ge (fun h => hij ((ripsFilteredBoundary d F).boundary_upper i j h))

theorem rips_threshold_monotone (d : V → V → ℝ) :
    Monotone (FaceLabel.threshold d ∘ enumerateFaces d) := by
  intro i j hij
  have grades := FaceLabel.grade_le_of_grade_key_le d
    ((enumerateFaces_key_le_iff d i j).mpr hij)
  have levels := (ordered_levels d).monotone grades
  change (ordered_levels d ((enumerateFaces d i).grade d)).val ≤
    (ordered_levels d ((enumerateFaces d j).grade d)).val at levels
  simpa only [Function.comp_apply, FaceLabel.grade_level] using levels

variable {d : V → V → ℝ} {F : Type u} [Field F]

/-- At the Rips enumeration the change to fixed boundary coordinates is the identity. -/
def rips_fixed_coordinates (d : V → V → ℝ) (F : Type u) [Field F] :
    CoordinateChange (ripsFilteredBoundary d F)
      ((rips_fixed_boundary V F).matrixIn (rips_ordered_basis d F))
      (FaceLabel.threshold d ∘ enumerateFaces d)
      (FaceLabel.threshold d ∘ (rips_ordered_basis d F).enumerate) where
  sourceIndex := Equiv.refl _
  degree_eq _ := rfl
  boundary_eq _ _ := rfl
  grade_eq _ := rfl

variable (output : (ripsFilteredBoundary d F).Reduction) (k : ℕ)

/-- The real birth in the finite-stage construction is the real grade of its face. -/
theorem rips_birth_eq_realBirth (i : output.Births k) :
    intervalBirth output k i = realBirth output (FaceLabel.threshold d ∘ enumerateFaces d) k i :=
  FaceLabel.grade_level d (enumerateFaces d i.val)

/-- The real death reads the same pivot face in both constructions. An unpaired
birth has infinite death in both readings. -/
theorem rips_death_eq_realDeath (i : output.Births k) :
    intervalDeath output k i = realDeath output (FaceLabel.threshold d ∘ enumerateFaces d) k i := by
  classical
  by_cases paired : ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val
  · simp only [intervalDeath, intervalDeathStage, realDeath, dif_pos paired, WithTop.map_coe,
      Function.comp_apply, realLevel, FaceLabel.grade_level]
  · simp only [intervalDeath, intervalDeathStage, realDeath, dif_neg paired, WithTop.map_top]

/-- Labels of the actual nonempty real intervals from a valid finite-stage Rips reduction. -/
abbrev RipsBarcodeLabels :=
  NonemptyLabels (intervalBirth output k) (intervalDeath output k)

/-- The nonempty real intervals of the published Rips construction, with their labels. -/
def rips_barcode : RipsBarcodeLabels output k → Interval :=
  intervalAt

theorem rips_barcode_in_order_hasMatching_zero :
    HasMatching (rips_barcode output k)
      ((rips_fixed_boundary V F).barcodeIn (rips_ordered_basis d F) (FaceLabel.threshold d) k) 0 := by
  let f := FaceLabel.threshold d ∘ enumerateFaces d
  have births : intervalBirth output k = realBirth output f k :=
    funext (rips_birth_eq_realBirth output k)
  have deaths : intervalDeath output k = realDeath output f k :=
    funext (rips_death_eq_realDeath output k)
  let matching_at_endpoints (birth : output.Births k → ℝ) (death : output.Births k → WithTop ℝ) : Prop :=
    HasMatching (intervalAt (birth := birth) (death := death))
      ((rips_fixed_boundary V F).barcodeIn (rips_ordered_basis d F) (FaceLabel.threshold d) k) 0
  have matrix_matching : matching_at_endpoints (realBirth output f k) (realDeath output f k) :=
    (rips_fixed_coordinates d F).reduction_hasMatching_zero
      (rips_threshold_monotone d) (rips_threshold_monotone d) output
      ((rips_fixed_boundary V F).reductionIn (rips_ordered_basis d F)) k
  exact Eq.mpr (congrArg₂ matching_at_endpoints births deaths) matrix_matching

/-- The actual real Rips intervals from any complete legal reduction match the
barcode of the fixed simplicial boundary at the true face grades with cost zero.

Math Workspace anchor: h-bb3ad69c1d2cc6dd -/
theorem rips_barcode_hasMatching_zero (d : V → V → ℝ) (F : Type u) [Field F]
    (output : (ripsFilteredBoundary d F).Reduction) (k : ℕ) :
    HasMatching (rips_barcode output k)
      ((rips_fixed_boundary V F).barcode (FaceLabel.threshold d) (rips_threshold_admissible d F) k) 0 := by
  let P := rips_fixed_boundary V F
  let basis := rips_ordered_basis d F
  let f := FaceLabel.threshold d
  let valid := rips_threshold_admissible d F
  have reordering := P.reorder_hasMatching_zero basis (P.basisAt f valid) f
    (rips_threshold_monotone d) (P.basisAt_monotone f valid) k
  simpa only [zero_add] using (rips_barcode_in_order_hasMatching_zero output k).trans reordering

end

end MathLibrary.Topology.Persistence.Stability
