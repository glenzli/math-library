import MathLibrary.Topology.RipsStages.CriticalLevels
import MathLibrary.Topology.Persistence.IntervalRanks

/-!
# Real interval coordinates from the finite Rips stages
-/

namespace MathLibrary.Topology.RipsStages

open Persistence

variable {V ι F : Type*} [Fintype V] [Field F]
variable (d : V → V → ℝ)

noncomputable section

abbrev Stage := Fin (critical_levels d).card

/-- The real level represented by an index in the finite order. -/
def realLevel (j : Stage d) : ℝ :=
  (ordered_levels d j).val

/-- Actual distance levels enter exactly at their real threshold. The artificial initial
level is used only for the empty initial stage. -/
theorem stage_index_test (j : Stage d) (actual : realLevel d j ∈ pairwise_thresholds d) (t : ℝ) :
    j ≤ stage_index d t ↔ realLevel d j ≤ t := by
  have fold : realLevel d (stage_index d t) = threshold_level d t := by
    change (ordered_levels d ((ordered_levels d).symm
      ⟨threshold_level d t, threshold_level_mem_critical d t⟩)).val = _
    rw [OrderIso.apply_symm_apply]
  calc
    j ≤ stage_index d t ↔ realLevel d j ≤ realLevel d (stage_index d t) :=
      (ordered_levels d).le_iff_le.symm
    _ ↔ realLevel d j ≤ t := by
      rw [fold]
      exact pairwise_le_threshold_level_iff d actual t

/-- Live labels of a real half-open interval module. -/
def realAlive (birth : ι → ℝ) (death : ι → WithTop ℝ) (t : ℝ) (i : ι) : Prop :=
  birth i ≤ t ∧ (t : WithTop ℝ) < death i

abbrev RealSlice (F : Type*) (birth : ι → ℝ) (death : ι → WithTop ℝ) (t : ℝ) :=
  {i // realAlive birth death t i} → F

/-- The structure map keeps surviving coordinates and sends missing coordinates to zero. -/
def realTransition (birth : ι → ℝ) (death : ι → WithTop ℝ) (r s : ℝ) :
    RealSlice F birth death r →ₗ[F] RealSlice F birth death s := by
  classical
  exact
    { toFun := fun v i => if h : realAlive birth death r i.val then v ⟨i.val, h⟩ else 0
      map_add' := fun v w => by
        funext i
        by_cases h : realAlive birth death r i.val <;> simp [h]
      map_smul' := fun a v => by
        funext i
        by_cases h : realAlive birth death r i.val <;> simp [h] }

private theorem order_lt_transfer {j : Stage d} (actual : realLevel d j ∈ pairwise_thresholds d)
    (t : ℝ) :
    (stage_index d t).val < j.val ↔ t < realLevel d j := by
  have bound := stage_index_test d j actual t
  constructor
  · intro h
    exact lt_of_not_ge (fun hr => (not_le_of_gt h) (bound.mpr hr))
  · intro h
    exact lt_of_not_ge (fun hs => (not_le_of_gt h) (bound.mp hs))

/-- Passing back to real thresholds retains precisely the live finite-stage labels.
Every endpoint other than infinity uses an actual pairwise level.

Math Workspace anchor: h-76520cac4aa6ce69 -/
theorem alive_at_real_threshold (birth : ι → Stage d) (death : ι → WithTop (Stage d))
    (birth_actual : ∀ i, realLevel d (birth i) ∈ pairwise_thresholds d)
    (death_actual : ∀ i (j : Stage d), death i = (j : WithTop (Stage d)) → realLevel d j ∈ pairwise_thresholds d)
    (t : ℝ) (i : ι) :
    alive (fun l => (birth l).val) (fun l => (death l).map Fin.val) (stage_index d t).val i ↔
      realAlive (fun l => realLevel d (birth l)) (fun l => (death l).map (realLevel d)) t i := by
  apply and_congr (stage_index_test d (birth i) (birth_actual i) t)
  change ((stage_index d t).val : WithTop ℕ) < (death i).map Fin.val ↔
    (t : WithTop ℝ) < (death i).map (realLevel d)
  generalize hdeath : death i = endpoint
  cases endpoint using WithTop.recTopCoe with
  | top => simp
  | coe j =>
    simp only [WithTop.map_coe]
    have h : (stage_index d t).val < j.val ↔ t < realLevel d j :=
      order_lt_transfer d (death_actual i j hdeath) t
    exact WithTop.coe_lt_coe.trans (h.trans WithTop.coe_lt_coe.symm)

/-- The finite-stage slice and the real-threshold slice have the same live coordinates.

Math Workspace anchor: h-76520cac4aa6ce69 -/
def realSliceEquiv (birth : ι → Stage d) (death : ι → WithTop (Stage d))
    (birth_actual : ∀ i, realLevel d (birth i) ∈ pairwise_thresholds d)
    (death_actual : ∀ i (j : Stage d), death i = (j : WithTop (Stage d)) → realLevel d j ∈ pairwise_thresholds d)
    (t : ℝ) :
    Slice F (fun i => (birth i).val) (fun i => (death i).map Fin.val) (stage_index d t).val ≃ₗ[F]
      RealSlice F (fun i => realLevel d (birth i)) (fun i => (death i).map (realLevel d)) t :=
  { toFun := fun v i => v ⟨i.val, (alive_at_real_threshold d birth death birth_actual death_actual t i.val).2 i.2⟩
    invFun := fun v i => v ⟨i.val, (alive_at_real_threshold d birth death birth_actual death_actual t i.val).1 i.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The slice identifications intertwine the actual maps, not only their dimensions.

Math Workspace anchor: h-76520cac4aa6ce69 -/
theorem realSlice_natural (birth : ι → Stage d) (death : ι → WithTop (Stage d))
    (birth_actual : ∀ i, realLevel d (birth i) ∈ pairwise_thresholds d)
    (death_actual : ∀ i (j : Stage d), death i = (j : WithTop (Stage d)) → realLevel d j ∈ pairwise_thresholds d)
    (r s : ℝ)
    (v : Slice F (fun i => (birth i).val) (fun i => (death i).map Fin.val) (stage_index d r).val) :
    realSliceEquiv d birth death birth_actual death_actual s
        (transition (fun i => (birth i).val) (fun i => (death i).map Fin.val)
          (stage_index d r).val (stage_index d s).val v) =
      realTransition (fun i => realLevel d (birth i)) (fun i => (death i).map (realLevel d)) r s
        (realSliceEquiv d birth death birth_actual death_actual r v) := by
  classical
  funext i
  have agree := alive_at_real_threshold d birth death birth_actual death_actual r i.val
  by_cases h : alive (fun j => (birth j).val) (fun j => (death j).map Fin.val) (stage_index d r).val i.val
  · simp [realSliceEquiv, transition, realTransition, h, agree.mp h]
  · simp [realSliceEquiv, transition, realTransition, h, mt agree.mpr h]

end

end MathLibrary.Topology.RipsStages
