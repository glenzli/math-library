import MathLibrary.Topology.PersistenceStability.CommonOrderBarcodes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Different cycle representatives for the same persistent class

The ordered labels are q, a, b, the filler, and c. The degree-one
generators a, b and c all have boundary q. The filler has boundary b-a.
The last generator c enters at grade one; every other generator enters at zero.
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.Persistence

open BoundaryIntervals Stability
open scoped Classical Matrix

noncomputable section

variable (F : Type*) [Field F]

private def fillerSign (swapped : Bool) : F :=
  if swapped then -1 else 1

private theorem fillerSign_ne_zero (swapped : Bool) : fillerSign F swapped ≠ 0 := by
  cases swapped <;> simp [fillerSign]

/-- The same oriented differential read with the two tied degree-one generators exchanged. -/
def representativeMatrix (swapped : Bool) : Matrix (Fin 5) (Fin 5) F :=
  !![0, 1, 1, 0, 1;
     0, 0, 0, -fillerSign F swapped, 0;
     0, 0, 0, fillerSign F swapped, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

private def representativeDegree : Fin 5 → ℕ := ![0, 1, 1, 2, 1]

private def representativeGrade : Fin 5 → ℕ := ![0, 0, 0, 0, 1]

/-- Both ordered matrices have the same degrees and filtration levels.

Math Workspace anchor: h-031f12170f2ad225 -/
def representativeBoundary (swapped : Bool) : FilteredBoundary F 5 where
  boundary := representativeMatrix F swapped
  degree := representativeDegree
  grade := representativeGrade
  square_zero := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [representativeMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
  boundary_degree := by
    intro i j nonzero
    fin_cases i <;> fin_cases j <;> simp_all [representativeMatrix, representativeDegree]
  boundary_upper := by
    intro i j ordered
    fin_cases i <;> fin_cases j <;> simp_all [representativeMatrix]
  monotone_grade := by
    intro i j ordered
    fin_cases i <;> fin_cases j <;> simp_all [representativeGrade]

private def tiedSwap : Fin 5 ≃ Fin 5 := Equiv.swap 1 2

private theorem tiedSwap_indices (i : Fin 5) : tiedSwap i = (![0, 2, 1, 3, 4] : Fin 5 → Fin 5) i := by
  fin_cases i <;> decide

private theorem tiedSwap_degree (i : Fin 5) : representativeDegree (tiedSwap i) = representativeDegree i := by
  fin_cases i <;> decide

private theorem tiedSwap_grade (i : Fin 5) : representativeGrade (tiedSwap i) = representativeGrade i := by
  fin_cases i <;> decide

/-- Swapping the two tied labels changes only the coordinate order of this filtered complex. -/
theorem representativeMatrix_reorder (i j : Fin 5) :
    representativeMatrix F true i j = representativeMatrix F false (tiedSwap i) (tiedSwap j) := by
  fin_cases i <;> fin_cases j <;> norm_num [representativeMatrix, fillerSign, tiedSwap_indices] <;> rfl

/-- The two orders preserve the degrees, actual differential, and real grades.

Math Workspace anchor: h-031f12170f2ad225 -/
def representativeReordering :
    CoordinateChange (representativeBoundary F false) (representativeBoundary F true)
      (fun i => (representativeGrade i : ℝ)) (fun i => (representativeGrade i : ℝ)) where
  sourceIndex := tiedSwap
  degree_eq i := (tiedSwap_degree i).symm
  boundary_eq := representativeMatrix_reorder F
  grade_eq i := congrArg (fun k : ℕ => (k : ℝ)) (tiedSwap_grade i).symm

private def firstCancellation (swapped : Bool) :=
  subtract_column (representativeMatrix F swapped) 2 1 1

private def finalColumns (swapped : Bool) : Matrix (Fin 5) (Fin 5) F :=
  !![0, 1, 0, 0, 0;
     0, 0, 0, -fillerSign F swapped, 0;
     0, 0, 0, fillerSign F swapped, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

private def changedBasis : Matrix (Fin 5) (Fin 5) F :=
  !![1, 0, 0, 0, 0;
     0, 1, -1, 0, -1;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1]

private theorem originalLeading (swapped : Bool) (j : Fin 5) (edge : j = 1 ∨ j = 2 ∨ j = 4) :
    LeadingAt (fun i => representativeMatrix F swapped i j) 0 := by
  rcases edge with rfl | rfl | rfl
  all_goals
    refine ⟨one_ne_zero, ?_⟩
    intro i later
    fin_cases i <;> simp_all [representativeMatrix]

private theorem firstCancellation_one (swapped : Bool) (i : Fin 5) :
    firstCancellation F swapped i 1 = representativeMatrix F swapped i 1 := by
  norm_num [firstCancellation, subtract_column, Matrix.updateCol_apply, Fin.ext_iff]

private theorem firstCancellation_four (swapped : Bool) (i : Fin 5) :
    firstCancellation F swapped i 4 = representativeMatrix F swapped i 4 := by
  norm_num [firstCancellation, subtract_column, Matrix.updateCol_apply, Fin.ext_iff]

private theorem final_trace (swapped : Bool) :
    ColumnReductionTrace (representativeMatrix F swapped) 4 (changedBasis F) (finalColumns F swapped) := by
  let D := representativeMatrix F swapped
  have first : ColumnReductionTrace D 2 (subtract_column 1 2 1 1) (firstCancellation F swapped) := by
    have step := ColumnReductionTrace.cancel (D := D) (j := 2) (k := 1) (p := 0)
      (by decide) (by decide) (originalLeading F swapped 2 (Or.inr (Or.inl rfl)))
      (originalLeading F swapped 1 (Or.inl rfl)) ColumnReductionTrace.start
    have quotient : D 0 2 / D 0 1 = 1 := by simp [D, representativeMatrix]
    simpa only [quotient, firstCancellation, D] using step
  have left_leading : LeadingAt (fun i => firstCancellation F swapped i 1) 0 := by
    simpa only [firstCancellation_one] using originalLeading F swapped 1 (Or.inl rfl)
  have right_leading : LeadingAt (fun i => firstCancellation F swapped i 4) 0 := by
    simpa only [firstCancellation_four] using originalLeading F swapped 4 (Or.inr (Or.inr rfl))
  have step := ColumnReductionTrace.cancel (D := D) (j := 4) (k := 1) (p := 0)
    (by decide) (by decide) right_leading left_leading first
  have quotient : firstCancellation F swapped 0 4 / firstCancellation F swapped 0 1 = 1 := by
    simp [firstCancellation_four, firstCancellation_one, representativeMatrix]
  have basis_eq : subtract_column (subtract_column (1 : Matrix (Fin 5) (Fin 5) F) 2 1 1) 4 1 1 =
      changedBasis F := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [subtract_column, Matrix.updateCol_apply, changedBasis, Matrix.one_apply, Fin.ext_iff]
  have columns_eq : subtract_column (firstCancellation F swapped) 4 1 1 = finalColumns F swapped := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [firstCancellation, subtract_column, Matrix.updateCol_apply, representativeMatrix, finalColumns, Fin.ext_iff]
    all_goals first | rfl | exact sub_self (1 : F)
  simpa only [quotient, basis_eq, columns_eq] using step

private theorem final_one_leading (swapped : Bool) :
    LeadingAt (fun i => finalColumns F swapped i 1) 0 := by
  refine ⟨one_ne_zero, ?_⟩
  intro i hi
  fin_cases i <;> simp_all [finalColumns]

private theorem final_filler_leading (swapped : Bool) :
    LeadingAt (fun i => finalColumns F swapped i 3) 2 := by
  refine ⟨fillerSign_ne_zero F swapped, ?_⟩
  intro i hi
  fin_cases i <;> simp_all [finalColumns]

private theorem final_pivots (swapped : Bool) {j p : Fin 5}
    (lead : LeadingAt (fun i => finalColumns F swapped i j) p) :
    (j = 1 ∧ p = 0) ∨ (j = 3 ∧ p = 2) := by
  fin_cases j
  · exact (lead.1 (by fin_cases p <;> rfl)).elim
  · exact Or.inl ⟨rfl, leadingAt_unique lead (final_one_leading F swapped)⟩
  · exact (lead.1 (by fin_cases p <;> rfl)).elim
  · exact Or.inr ⟨rfl, leadingAt_unique lead (final_filler_leading F swapped)⟩
  · exact (lead.1 (by fin_cases p <;> rfl)).elim

/-- Two actual column cancellations yield a complete legal reduction in either order.

Math Workspace anchor: h-031f12170f2ad225 -/
def representativeReduction (swapped : Bool) : (representativeBoundary F swapped).Reduction where
  reduction := {
    basis := changedBasis F
    reduced := finalColumns F swapped
    formula := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [representativeBoundary, representativeMatrix, finalColumns, changedBasis,
          Matrix.mul_apply, Fin.sum_univ_succ]
    diag := by
      intro i
      fin_cases i <;> rfl
    upper := by
      intro i j ordered
      fin_cases i <;> fin_cases j <;> simp_all [changedBasis]
    basis_degree := by
      intro i j nonzero
      fin_cases i <;> fin_cases j <;> simp_all [representativeBoundary, representativeDegree, changedBasis]
    reduced_degree := by
      intro i j nonzero
      fin_cases i <;> fin_cases j <;> simp_all [representativeBoundary, representativeDegree, finalColumns]
    lastColumn := 4
    history := final_trace F swapped }
  reduced := by
    intro j k p _ _ hj hk
    rcases final_pivots F swapped hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases final_pivots F swapped hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all

/-- The last column gives a surviving degree-one birth in either order. -/
def representativeBirth (swapped : Bool) : (representativeReduction F swapped).Births 1 :=
  ⟨4, by
    exact ⟨funext (fun i => by fin_cases i <;> rfl), rfl⟩⟩

/-- The infinite bar from the last column starts at grade one.

Math Workspace anchor: h-031f12170f2ad225 -/
theorem representative_birth_and_infinite_death (swapped : Bool) :
    (representativeReduction F swapped).birth 1 (representativeBirth F swapped) = 1 ∧
    (representativeReduction F swapped).death 1 (representativeBirth F swapped) = ⊤ := by
  refine ⟨rfl, ?_⟩
  have unpaired : ¬ ∃ j, LeadingAt (fun i => finalColumns F swapped i j) 4 := by
    rintro ⟨j, pivot⟩
    rcases final_pivots F swapped pivot with ⟨_, equal⟩ | ⟨_, equal⟩ <;> contradiction
  change deathGrade (finalColumns F swapped) representativeGrade 4 = ⊤
  simp only [deathGrade, dif_neg unpaired]

private def representativeVector (swapped : Bool) : Fin 5 → F :=
  if swapped then ![0, 0, -1, 0, 1] else ![0, -1, 0, 0, 1]

/-- Read both surviving change-of-basis columns in the original common coordinates.

Math Workspace anchor: h-031f12170f2ad225 -/
theorem representative_reduction_vectors :
    (fun i => (representativeReduction F false).reduction.basis i 4) = representativeVector F false ∧
    (fun i => (representativeReduction F true).reduction.basis (tiedSwap i) 4) = representativeVector F true := by
  constructor <;> funext i <;> fin_cases i <;> rfl

variable {t : ℕ}

/-- The two actual output vectors, regarded as cycles in the common threshold complex. -/
def representativeCycle (swapped : Bool) (entered : 1 ≤ t) :
    (representativeBoundary F false).cycles 1 t := by
  refine ⟨representativeVector F swapped, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro i wrong_degree
    cases swapped <;> fin_cases i <;> simp_all [representativeBoundary, representativeDegree, representativeVector]
  · intro i not_entered
    have max_grade : (representativeBoundary F false).grade i ≤ 1 := by
      change representativeGrade i ≤ 1
      fin_cases i <;> decide
    exact (not_lt_of_ge (max_grade.trans entered) not_entered).elim
  · change representativeMatrix F false *ᵥ representativeVector F swapped = 0
    funext i
    cases swapped <;> fin_cases i <;>
      norm_num [representativeMatrix, fillerSign, representativeVector, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private def fillerChain (entered : 1 ≤ t) : (representativeBoundary F false).chains 2 t := by
  refine ⟨![0, 0, 0, 1, 0], ⟨?_, ?_⟩⟩
  · intro i wrong_degree
    fin_cases i <;> simp_all [representativeBoundary, representativeDegree]
  · intro i not_entered
    have max_grade : (representativeBoundary F false).grade i ≤ 1 := by
      change representativeGrade i ≤ 1
      fin_cases i <;> decide
    exact (not_lt_of_ge (max_grade.trans entered) not_entered).elim

/-- At any threshold containing the last generator the chosen cycles differ by the actual
boundary of the filler.

Math Workspace anchor: h-031f12170f2ad225 -/
theorem representative_difference_is_boundary (entered : 1 ≤ t) :
    representativeCycle F false entered - representativeCycle F true entered =
      (representativeBoundary F false).incoming 1 t (fillerChain F entered) := by
  apply Subtype.ext
  change representativeVector F false - representativeVector F true =
    representativeMatrix F false *ᵥ ![0, 0, 0, 1, 0]
  funext i
  fin_cases i <;> norm_num [representativeVector, representativeMatrix, fillerSign,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The two legal tie orders produce distinct cycles representing the same nonzero class.

Math Workspace anchor: h-031f12170f2ad225 -/
theorem distinct_representatives_same_nonzero_homology (entered : 1 ≤ t) :
    representativeCycle F false entered ≠ representativeCycle F true entered ∧
    (Submodule.Quotient.mk (representativeCycle F false entered) :
      (representativeBoundary F false).Homology 1 t) =
      Submodule.Quotient.mk (representativeCycle F true entered) ∧
    (Submodule.Quotient.mk (representativeCycle F false entered) :
      (representativeBoundary F false).Homology 1 t) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro equal
    have coordinate := congrArg
      (fun x : (representativeBoundary F false).cycles 1 t => x.val 1) equal
    change -(1 : F) = 0 at coordinate
    exact (neg_ne_zero.mpr one_ne_zero) coordinate
  · apply (Submodule.Quotient.eq _).mpr
    exact ⟨fillerChain F entered, (representative_difference_is_boundary F entered).symm⟩
  · intro zero
    obtain ⟨chain, boundary⟩ := (Submodule.Quotient.mk_eq_zero _).mp zero
    have coordinate := congrArg
      (fun x : (representativeBoundary F false).cycles 1 t => x.val 4) boundary
    change (representativeMatrix F false *ᵥ chain.val) 4 = 1 at coordinate
    simp [representativeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at coordinate

/-- Changing the representatives leaves the actual barcodes at zero bottleneck budget.

Math Workspace anchor: h-031f12170f2ad225 -/
theorem representative_reordering_hasMatching_zero (k : ℕ) :
    MathLibrary.Topology.PersistenceStability.HasMatching
      (realBarcode (representativeReduction F false) (fun i => (representativeGrade i : ℝ)) k)
      (realBarcode (representativeReduction F true) (fun i => (representativeGrade i : ℝ)) k) 0 := by
  have order : Monotone (fun i => (representativeGrade i : ℝ)) := by
    intro i j h
    have grades := (representativeBoundary F false).monotone_grade h
    change representativeGrade i ≤ representativeGrade j at grades
    exact Nat.cast_le.mpr grades
  exact (representativeReordering F).reduction_hasMatching_zero order order
    (representativeReduction F false) (representativeReduction F true) k

end

end MathLibrary.Topology.Persistence
