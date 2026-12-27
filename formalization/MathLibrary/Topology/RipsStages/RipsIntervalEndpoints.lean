import MathLibrary.Topology.RipsStages.FilteredFaceMatrix
import MathLibrary.Topology.RipsStages.RealIntervals
import MathLibrary.Topology.PersistenceComparison.IntervalDecomposition

/-!
# The actual endpoints selected by Rips column reduction
-/

namespace MathLibrary.Topology.RipsStages

open Persistence Persistence.BoundaryIntervals

universe u

variable {V : Type u} [LinearOrder V] [Fintype V]
variable {d : V → V → ℝ} {F : Type u} [Field F]

noncomputable section

variable (output : (ripsFilteredBoundary d F).Reduction)

/-- The birth stage is the first stage of the face with the zero column. -/
def intervalBirthStage (k : ℕ) (i : output.Births k) : Stage d :=
  (enumerateFaces d i.val).grade d

/-- A paired birth dies in the stage of its unique pivot column. An unpaired birth
has no finite death. -/
def intervalDeathStage (k : ℕ) (i : output.Births k) : WithTop (Stage d) := by
  classical
  exact if h : ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val then
    ((enumerateFaces d (Classical.choose h)).grade d : WithTop (Stage d))
  else ⊤

@[simp] theorem intervalBirthStage_val (k : ℕ) (i : output.Births k) :
    (intervalBirthStage output k i).val = output.birth k i :=
  rfl

@[simp] theorem intervalDeathStage_val (k : ℕ) (i : output.Births k) :
    (intervalDeathStage output k i).map Fin.val = output.death k i := by
  classical
  by_cases h : ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val
  · rw [intervalDeathStage, dif_pos h, WithTop.map_coe, FilteredBoundary.Reduction.death,
      deathGrade, dif_pos h]
    rfl
  · rw [intervalDeathStage, dif_neg h, WithTop.map_top, FilteredBoundary.Reduction.death,
      deathGrade, dif_neg h]

/-- Math Workspace anchor: h-91329d4c303c6b9f -/
theorem intervalBirth_actual (k : ℕ) (i : output.Births k) :
    realLevel d (intervalBirthStage output k i) ∈ pairwise_thresholds d :=
  FaceLabel.grade_level_mem_pairwise d (enumerateFaces d i.val)

/-- Math Workspace anchor: h-91329d4c303c6b9f -/
theorem intervalDeath_actual (k : ℕ) (i : output.Births k) (j : Stage d)
    (birth_dies : intervalDeathStage output k i = (j : WithTop (Stage d))) :
    realLevel d j ∈ pairwise_thresholds d := by
  classical
  by_cases h : ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val
  · rw [intervalDeathStage, dif_pos h, WithTop.coe_inj] at birth_dies
    rw [← birth_dies]
    exact FaceLabel.grade_level_mem_pairwise d (enumerateFaces d (Classical.choose h))
  · simp [intervalDeathStage, h] at birth_dies

/-- The real birth threshold is a genuine pairwise level. -/
def intervalBirth (k : ℕ) (i : output.Births k) : ℝ :=
  realLevel d (intervalBirthStage output k i)

/-- The real death threshold is a genuine pairwise level or infinity. -/
def intervalDeath (k : ℕ) (i : output.Births k) : WithTop ℝ :=
  (intervalDeathStage output k i).map (realLevel d)

/-- Math Workspace anchor: h-91329d4c303c6b9f -/
theorem intervalBirth_le_death (k : ℕ) (i : output.Births k) :
    (intervalBirth output k i : WithTop ℝ) ≤ intervalDeath output k i := by
  cases endpoint : intervalDeathStage output k i using WithTop.recTopCoe with
  | top => simp [intervalDeath, endpoint]
  | coe j =>
    have h := output.birth_le_death k i
    rw [← intervalBirthStage_val output k i, ← intervalDeathStage_val output k i,
      endpoint, WithTop.map_coe] at h
    have order : (intervalBirthStage output k i).val ≤ j.val := WithTop.coe_le_coe.mp h
    simp only [intervalBirth, intervalDeath, endpoint, WithTop.map_coe, WithTop.coe_le_coe]
    exact (ordered_levels d).monotone (show intervalBirthStage output k i ≤ j from order)

theorem ripsAlive_iff (k : ℕ) (t : ℝ) (i : output.Births k) :
    alive (output.birth k) (output.death k) (stage_index d t).val i ↔
      realAlive (intervalBirth output k) (intervalDeath output k) t i := by
  simpa only [alive, intervalBirthStage_val, intervalDeathStage_val] using
    alive_at_real_threshold d _ _ (intervalBirth_actual output k) (intervalDeath_actual output k) t i

/-- Relabel the finite matrix interval coordinates by their true real thresholds. -/
def matrixIntervalsAtReal (k : ℕ) (t : ℝ) :
    Slice F (output.birth k) (output.death k) (stage_index d t).val ≃ₗ[F]
      RealSlice F (intervalBirth output k) (intervalDeath output k) t :=
  { toFun := fun v i => v ⟨i.val, (ripsAlive_iff output k t i.val).2 i.property⟩
    invFun := fun v i => v ⟨i.val, (ripsAlive_iff output k t i.val).1 i.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Math Workspace anchor: h-91329d4c303c6b9f -/
theorem matrixIntervalsAtReal_natural (k : ℕ) (r s : ℝ)
    (v : Slice F (output.birth k) (output.death k) (stage_index d r).val) :
    matrixIntervalsAtReal output k s (transition (output.birth k) (output.death k)
        (stage_index d r).val (stage_index d s).val v) =
      realTransition (intervalBirth output k) (intervalDeath output k) r s
        (matrixIntervalsAtReal output k r v) := by
  classical
  funext i
  have h := ripsAlive_iff output k r i.val
  by_cases entered : alive (output.birth k) (output.death k) (stage_index d r).val i.val
  · simp [matrixIntervalsAtReal, transition, realTransition, entered, h.mp entered]
  · simp [matrixIntervalsAtReal, transition, realTransition, entered, mt h.mpr entered]

end

end MathLibrary.Topology.RipsStages
