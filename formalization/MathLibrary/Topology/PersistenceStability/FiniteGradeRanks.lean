import Mathlib.Data.Real.Basic
import MathLibrary.Topology.PersistenceComparison.FilteredHomology

/-!
# Finite ranks of real filtration grades
-/

namespace MathLibrary.Topology.Persistence.Stability

open BoundaryIntervals
open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι]

private def enteredGrades (f : ι → ℝ) (t : ℝ) : Finset ℝ :=
  (Finset.univ.image f).filter (· ≤ t)

/-- The number of distinct grades which have already entered, including the current grade. -/
def gradeRank (f : ι → ℝ) (t : ℝ) : ℕ :=
  (enteredGrades f t).card

private theorem enteredGrades_mono (f : ι → ℝ) : Monotone (enteredGrades f) := by
  intro r s hrs a ha
  rcases Finset.mem_filter.mp ha with ⟨from_f, entered⟩
  exact Finset.mem_filter.mpr ⟨from_f, entered.trans hrs⟩

theorem gradeRank_mono (f : ι → ℝ) : Monotone (gradeRank f) :=
  fun _ _ h => Finset.card_le_card (enteredGrades_mono f h)

private theorem gradeRank_lt_of_lt_grade (f : ι → ℝ) (i : ι) {t : ℝ} (h : t < f i) :
    gradeRank f t < gradeRank f (f i) := by
  apply Finset.card_lt_card
  have first := enteredGrades_mono f h.le
  have here : f i ∈ enteredGrades f (f i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), le_rfl⟩
  have not_before : f i ∉ enteredGrades f t := fun hi => h.not_ge (Finset.mem_filter.mp hi).2
  exact Finset.ssubset_iff_subset_ne.mpr ⟨first, fun eq => not_before (eq.symm ▸ here)⟩

/-- Each actual label enters at its stated real threshold, even when several labels share it. -/
theorem gradeRank_grade_le_iff (f : ι → ℝ) (i : ι) (t : ℝ) :
    gradeRank f (f i) ≤ gradeRank f t ↔ f i ≤ t :=
  ⟨fun h => le_of_not_gt (fun not_entered => (gradeRank_lt_of_lt_grade f i not_entered).not_ge h),
    fun h => gradeRank_mono f h⟩

/-- A death at the specified label has occurred at exactly the same real and discrete thresholds. -/
theorem gradeRank_lt_grade_iff (f : ι → ℝ) (i : ι) (t : ℝ) :
    gradeRank f t < gradeRank f (f i) ↔ t < f i := by
  rw [← not_le, gradeRank_grade_le_iff, not_le]

variable {F : Type*} [Field F] {n : ℕ}

/-- Apply new nondecreasing grades to one fixed ordered boundary without changing its entries,
degree labels or column algorithm. -/
def regrade (C : FilteredBoundary F n) (f : Fin n → ℝ) (order : Monotone f) : FilteredBoundary F n :=
  { C with
    grade := fun i => gradeRank f (f i)
    monotone_grade := fun _ _ h => gradeRank_mono f (order h) }

/-- The same legal reduction is valid after changing the grades within the common order.

Math Workspace anchor: h-68d75661e2e39544 -/
def regradeReduction {C : FilteredBoundary F n} (output : C.Reduction) (f : Fin n → ℝ)
    (order : Monotone f) : (regrade C f order).Reduction :=
  ⟨output.reduction, output.reduced⟩

/-- The threshold subspace of the regraded matrix uses the actual real grade condition.

Math Workspace anchor: h-68d75661e2e39544 -/
theorem mem_regrade_chains_iff (C : FilteredBoundary F n) (f : Fin n → ℝ) (order : Monotone f)
    (k : ℕ) (t : ℝ) (v : Fin n → F) :
    v ∈ (regrade C f order).chains k (gradeRank f t) ↔
      (∀ i, C.degree i ≠ k → v i = 0) ∧ (∀ i, t < f i → v i = 0) := by
  change ((∀ i, C.degree i ≠ k → v i = 0) ∧
    (∀ i, gradeRank f t < gradeRank f (f i) → v i = 0)) ↔ _
  simp only [gradeRank_lt_grade_iff]

end

end MathLibrary.Topology.Persistence.Stability
