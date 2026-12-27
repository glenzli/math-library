import MathLibrary.Topology.PersistenceStability.FiniteGradeRanks
import MathLibrary.Topology.PersistenceComparison.IntervalDecomposition
import MathLibrary.Topology.RipsStages.RealIntervals

/-!
# Read the real endpoints of one fixed reduction at different grades
-/

namespace MathLibrary.Topology.Persistence.Stability

open BoundaryIntervals RipsStages
open scoped Classical

variable {F : Type*} [Field F] {n : ℕ} {C : FilteredBoundary F n}

noncomputable section

variable (output : C.Reduction) (f : Fin n → ℝ)

def realBirth (k : ℕ) (i : output.Births k) : ℝ :=
  f i.val

def realDeath (k : ℕ) (i : output.Births k) : WithTop ℝ :=
  if h : ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val then
    (f (Classical.choose h) : WithTop ℝ)
  else ⊤

theorem realBirth_le_death (order : Monotone f) (k : ℕ) (i : output.Births k) :
    (realBirth output f k i : WithTop ℝ) ≤ realDeath output f k i := by
  unfold realBirth realDeath
  split
  next witness =>
    apply WithTop.coe_le_coe.mpr
    exact order (reduced_pivot_precedes_column C.boundary output.reduction.basis
      output.reduction.reduced output.reduction.formula C.boundary_upper output.reduction.upper
      (Classical.choose_spec witness)).le
  next => exact le_top

@[simp] theorem regrade_birth (order : Monotone f) (k : ℕ) (i : output.Births k) :
    (regradeReduction output f order).birth k i = gradeRank f (realBirth output f k i) :=
  rfl

@[simp] theorem regrade_death (order : Monotone f) (k : ℕ) (i : output.Births k) :
    (regradeReduction output f order).death k i = (realDeath output f k i).map (gradeRank f) := by
  by_cases pair : ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val
  · simp only [realDeath, dif_pos pair, WithTop.map_coe]
    change deathGrade output.reduction.reduced (fun j => gradeRank f (f j)) i.val = _
    rw [deathGrade, dif_pos pair]
    rfl
  · simp only [realDeath, dif_neg pair, WithTop.map_top]
    change deathGrade output.reduction.reduced (fun j => gradeRank f (f j)) i.val = _
    rw [deathGrade, dif_neg pair]

/-- Under a common basis order, changing the grades changes only the endpoints read from
the fixed reduction. The live interval labels agree with the discrete extraction.

Math Workspace anchor: h-68d75661e2e39544 -/
theorem regrade_alive_iff (order : Monotone f) (k : ℕ) (t : ℝ) (i : output.Births k) :
    alive ((regradeReduction output f order).birth k) ((regradeReduction output f order).death k)
        (gradeRank f t) i ↔ realAlive (realBirth output f k) (realDeath output f k) t i := by
  unfold alive realAlive
  rw [regrade_birth, regrade_death]
  apply and_congr (gradeRank_grade_le_iff f i.val t)
  by_cases pair : ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val
  · rw [realDeath, dif_pos pair, WithTop.map_coe]
    exact WithTop.coe_lt_coe.trans ((gradeRank_lt_grade_iff f (Classical.choose pair) t).trans
      WithTop.coe_lt_coe.symm)
  · simp [realDeath, pair]

/-- The interval coordinates over real thresholds use the same labels and values. -/
def regradedSliceIso (order : Monotone f) (k : ℕ) (t : ℝ) :
    Slice F ((regradeReduction output f order).birth k) ((regradeReduction output f order).death k)
        (gradeRank f t) ≃ₗ[F] RealSlice F (realBirth output f k) (realDeath output f k) t where
  toFun v i := v ⟨i.val, (regrade_alive_iff output f order k t i.val).2 i.property⟩
  invFun v i := v ⟨i.val, (regrade_alive_iff output f order k t i.val).1 i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem regradedSliceIso_natural (order : Monotone f) (k : ℕ) (r s : ℝ)
    (v : Slice F ((regradeReduction output f order).birth k) ((regradeReduction output f order).death k)
      (gradeRank f r)) :
    regradedSliceIso output f order k s (transition ((regradeReduction output f order).birth k)
      ((regradeReduction output f order).death k) (gradeRank f r) (gradeRank f s) v) =
    realTransition (realBirth output f k) (realDeath output f k) r s (regradedSliceIso output f order k r v) := by
  funext i
  have same := regrade_alive_iff output f order k r i.val
  by_cases enters : realAlive (realBirth output f k) (realDeath output f k) r i.val
  · simp [regradedSliceIso, transition, realTransition, enters, same.mpr enters]
  · simp [regradedSliceIso, transition, realTransition, enters, mt same.mp enters]

end

end MathLibrary.Topology.Persistence.Stability
