import MathLibrary.Topology.PersistenceComparison.FilteredHomology
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Ordering a finite homogeneous boundary matrix by filtration grades

Each nonzero boundary coefficient weakly decreases the real grade and strictly
decreases the chain degree. Ordering the basis by grade, degree, and the fixed
label order therefore places every nonzero coefficient above the diagonal.
-/

namespace MathLibrary.Topology.PersistenceStability

open Persistence.BoundaryIntervals

noncomputable section

variable {ι F : Type*}

abbrev BasisIndex (ι : Type*) [Fintype ι] := Fin (Fintype.card ι)

/-- A coordinate enumeration in which each boundary coefficient goes from a later
column to an earlier row. The enumeration can be reused for any compatible grading. -/
structure OrderedBasis [Fintype ι] [Field F] (A : Matrix ι ι F) where
  enumerate : BasisIndex ι ≃ ι
  nonzero_lt : ∀ {i j : BasisIndex ι}, A (enumerate i) (enumerate j) ≠ 0 → i < j

/-- Resolve grading ties by chain degree and then by the fixed label order. -/
def degree_tie_key (degree : ι → ℕ) (i : ι) : ℕ ×ₗ ι := toLex (degree i, i)

theorem degree_tie_key_injective (degree : ι → ℕ) : Function.Injective (degree_tie_key degree) :=
  fun _ _ h => congrArg (fun p => (ofLex p).2) h

theorem degree_tie_key_lt_of_degree_lt [LT ι] (degree : ι → ℕ) {i j : ι} (h : degree i < degree j) :
    degree_tie_key degree i < degree_tie_key degree j :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

/-- The filtration order, refined first by chain degree and then by the label. -/
def grade_order_key (degree : ι → ℕ) (h : ι → ℝ) (i : ι) : ℝ ×ₗ (ℕ ×ₗ ι) :=
  toLex (h i, degree_tie_key degree i)

theorem grade_order_key_injective (degree : ι → ℕ) (h : ι → ℝ) :
    Function.Injective (grade_order_key degree h) :=
  fun _ _ heq => degree_tie_key_injective degree (congrArg (fun p => (ofLex p).2) heq)

section GradeOrdering

variable [LinearOrder ι]

theorem grade_le_of_grade_order_key_le (degree : ι → ℕ) (h : ι → ℝ) {i j : ι}
    (hij : grade_order_key degree h i ≤ grade_order_key degree h j) : h i ≤ h j := by
  rcases Prod.Lex.toLex_le_toLex.mp hij with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

theorem grade_order_key_lt_of_grade_le_of_degree_lt (degree : ι → ℕ) (h : ι → ℝ) {i j : ι}
    (h_grade : h i ≤ h j) (h_degree : degree i < degree j) :
    grade_order_key degree h i < grade_order_key degree h j := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases lt_or_eq_of_le h_grade with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, degree_tie_key_lt_of_degree_lt degree h_degree⟩

private structure GradeOrderedLabel (degree : ι → ℕ) (h : ι → ℝ) where
  label : ι

private def grade_ordered_label_equiv (degree : ι → ℕ) (h : ι → ℝ) :
    GradeOrderedLabel degree h ≃ ι where
  toFun := GradeOrderedLabel.label
  invFun := GradeOrderedLabel.mk
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype ι]

private instance (degree : ι → ℕ) (h : ι → ℝ) : Fintype (GradeOrderedLabel degree h) :=
  Fintype.ofEquiv _ (grade_ordered_label_equiv degree h).symm

private instance (degree : ι → ℕ) (h : ι → ℝ) : LinearOrder (GradeOrderedLabel degree h) :=
  LinearOrder.lift' (fun label => grade_order_key degree h label.label)
    ((grade_order_key_injective degree h).comp (grade_ordered_label_equiv degree h).injective)

private def ordered_index (degree : ι → ℕ) (h : ι → ℝ) :
    BasisIndex ι ≃o (Finset.univ : Finset (GradeOrderedLabel degree h)) :=
  (Finset.univ : Finset (GradeOrderedLabel degree h)).orderIsoOfFin
    (Finset.card_univ.trans (Fintype.card_congr (grade_ordered_label_equiv degree h)))

/-- The finite enumeration by the grade, degree, and label key. -/
def enumerate_by_grade (degree : ι → ℕ) (h : ι → ℝ) : BasisIndex ι ≃ ι :=
  (ordered_index degree h).toEquiv.trans
    ((Equiv.subtypeUnivEquiv fun label => Finset.mem_univ label).trans
      (grade_ordered_label_equiv degree h))

theorem enumerate_by_grade_key_le_iff (degree : ι → ℕ) (h : ι → ℝ) (i j : BasisIndex ι) :
    grade_order_key degree h (enumerate_by_grade degree h i) ≤
      grade_order_key degree h (enumerate_by_grade degree h j) ↔ i ≤ j :=
  (ordered_index degree h).le_iff_le

theorem enumerate_by_grade_key_lt_iff (degree : ι → ℕ) (h : ι → ℝ) (i j : BasisIndex ι) :
    grade_order_key degree h (enumerate_by_grade degree h i) <
      grade_order_key degree h (enumerate_by_grade degree h j) ↔ i < j :=
  (ordered_index degree h).lt_iff_lt

/-- Any grading that respects the same ordering key pulls back to a monotone grading
on the enumerated basis. -/
theorem monotone_enumerate_comp {β : Type*} [Preorder β] (degree : ι → ℕ) (h : ι → ℝ)
    (g : ι → β)
    (hg : ∀ ⦃i j⦄, grade_order_key degree h i ≤ grade_order_key degree h j → g i ≤ g j) :
    Monotone (g ∘ enumerate_by_grade degree h) :=
  fun i j hij => hg ((enumerate_by_grade_key_le_iff degree h i j).mpr hij)

theorem monotone_enumerate_grade (degree : ι → ℕ) (h : ι → ℝ) :
    Monotone (h ∘ enumerate_by_grade degree h) :=
  monotone_enumerate_comp degree h h (fun _ _ hij => grade_le_of_grade_order_key_le degree h hij)

end GradeOrdering

namespace OrderedBasis

variable [Fintype ι] [Field F] {A : Matrix ι ι F}

/-- A face-monotone grade gives an ordered basis by using the degree to resolve ties
between a boundary term and its source.

Math Workspace anchor: h-bc23c1368d23b6c6 -/
def of_grade [LinearOrder ι] (A : Matrix ι ι F) (degree : ι → ℕ) (h : ι → ℝ)
    (h_degree : ∀ i j, A i j ≠ 0 → degree j = degree i + 1)
    (h_face : ∀ i j, A i j ≠ 0 → h i ≤ h j) : OrderedBasis A where
  enumerate := enumerate_by_grade degree h
  nonzero_lt := by
    intro i j hij
    apply (enumerate_by_grade_key_lt_iff degree h i j).mp
    apply grade_order_key_lt_of_grade_le_of_degree_lt degree h (h_face _ _ hij)
    rw [h_degree _ _ hij]
    exact Nat.lt_succ_self _

variable [DecidableEq ι] (B : OrderedBasis A)

/-- The original boundary matrix in the new coordinates. -/
def reindexed_matrix : Matrix (BasisIndex ι) (BasisIndex ι) F :=
  Matrix.reindexAlgEquiv F F B.enumerate.symm A

@[simp] theorem reindexed_matrix_entry (i j : BasisIndex ι) :
    B.reindexed_matrix i j = A (B.enumerate i) (B.enumerate j) :=
  rfl

theorem reindexed_matrix_upper (i j : BasisIndex ι) (h : j ≤ i) :
    B.reindexed_matrix i j = 0 := by
  by_contra hij
  rw [reindexed_matrix_entry] at hij
  exact (not_lt_of_ge h) (B.nonzero_lt hij)

/-- The reindexed homogeneous boundary with an initial constant grading. Its coordinates
and differential can subsequently be used with any compatible filtration.

Math Workspace anchor: h-bc23c1368d23b6c6 -/
def filtered_boundary (degree : ι → ℕ) (h_square : A * A = 0)
    (h_degree : ∀ i j, A i j ≠ 0 → degree j = degree i + 1) :
    FilteredBoundary F (Fintype.card ι) where
  boundary := B.reindexed_matrix
  degree i := degree (B.enumerate i)
  grade _ := 0
  square_zero := by
    unfold reindexed_matrix
    rw [← map_mul, h_square, map_zero]
  boundary_degree i j hij := h_degree _ _ ((B.reindexed_matrix_entry i j) ▸ hij)
  boundary_upper := B.reindexed_matrix_upper
  monotone_grade := fun _ _ _ => le_rfl

end OrderedBasis

end

end MathLibrary.Topology.PersistenceStability
