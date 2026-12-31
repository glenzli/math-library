import MathLibrary.NetworkFlow.TransportationTightness

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Transportation

/-- Every left-subset deficit independently bounds the quantity left unshipped.

Math Workspace anchor: h-45478ee08f3d8456 -/
theorem deficit_le_unshipped {L R : Type*} [Fintype L] [Fintype R]
    {d : L → ℝ} {c : R → ℝ} {u x : L → R → ℝ} (hx : FeasiblePlan d c u x) (A : Finset L) :
    deficit d c u A ≤ demand d - quantity x := by
  have hlocal : (∑ l ∈ A, ∑ r, x l r) ≤ reachableCapacity c u A := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun r _ => selected_quantity_le_receiver_bound hx A r
  have hshort := Finset.sum_le_sum_of_subset_of_nonneg (s := A) (t := Finset.univ)
    (f := fun l => d l - ∑ r, x l r) (Finset.subset_univ A) (fun l _ _ => sub_nonneg.mpr (hx.2.1 l))
  simp only [Finset.sum_sub_distrib] at hshort
  unfold deficit demand quantity
  linarith

namespace ExerciseOne

def d : Fin 2 → ℝ := ![4, 2]
def c : Fin 2 → ℝ := ![2, 4]
def u : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![2, 2]]
def integerPlan : Fin 2 → Fin 2 → ℤ := ![![1, 2], ![1, 1]]

/-- Exercise 13.1, the deficits for the four subsets, in the answer's order.

Math Workspace anchor: h-5e57f01582b9e986 -/
theorem deficits : deficit d c u ∅ = 0 ∧ deficit d c u {0} = 1 ∧
    deficit d c u {1} = -2 ∧ deficit d c u Finset.univ = 0 := by
  norm_num [deficit, reachableCapacity, incomingCapacity, d, c, u, Fin.sum_univ_two, min_def]

/-- Exercise 13.1, the answer's integer witness is feasible and maximizes shipment among real plans.

Math Workspace anchor: h-e5b45eb1b0d43c68 -/
theorem optimal_integer_plan :
    FeasiblePlan d c u (fun l r => (integerPlan l r : ℝ)) ∧
      quantity (fun l r => (integerPlan l r : ℝ)) = 5 ∧
      ∀ y, FeasiblePlan d c u y → quantity y ≤ 5 := by
  refine ⟨⟨fun l r => ?_, fun l => ?_, fun r => ?_⟩, ?_, fun y hy => ?_⟩
  · fin_cases l <;> fin_cases r <;> norm_num [integerPlan, u]
  · fin_cases l <;> norm_num [integerPlan, d, Fin.sum_univ_two]
  · fin_cases r <;> norm_num [integerPlan, c, Fin.sum_univ_two]
  · norm_num [quantity, integerPlan, Fin.sum_univ_two]
  · have h := deficit_le_unshipped hy ({0} : Finset (Fin 2))
    rw [deficits.2.1] at h
    norm_num [demand, d, Fin.sum_univ_two] at h
    linarith

end ExerciseOne

namespace ExerciseTwo

def d : Fin 2 → ℝ := ![3, 1]
def c : Fin 2 → ℝ := ![2, 2]
def u : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![2, 2]]
def integerPlan : Fin 2 → Fin 2 → ℤ := ![![1, 1], ![1, 0]]

/-- The neighbor set tracks the existence of a positive route to each receiver. -/
noncomputable def neighbors (A : Finset (Fin 2)) : Finset (Fin 2) := by
  classical
  exact Finset.univ.filter fun r => ∃ l ∈ A, 0 < u l r

/-- Exercise 13.2, the weighted neighbor test passes for every selected left subset.

Math Workspace anchor: h-cb14f61d59f7cf22 -/
theorem weighted_neighbor_condition (A : Finset (Fin 2)) :
    (∑ l ∈ A, d l) ≤ ∑ r ∈ neighbors A, c r := by
  by_cases h : A.Nonempty
  · obtain ⟨l, hl⟩ := h
    have hall : neighbors A = Finset.univ := by
      ext r
      simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨l, hl, ?_⟩
      fin_cases l <;> fin_cases r <;> norm_num [u]
    rw [hall]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := d) (Finset.subset_univ A) (fun i _ _ => by
      fin_cases i <;> norm_num [d])
    norm_num [d, c, Fin.sum_univ_two] at hle ⊢
    exact hle
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, neighbors]

/-- Exercise 13.2, real route capacities give a deficit of one on the first row. -/
theorem first_row_deficit : reachableCapacity c u {0} = 2 ∧ deficit d c u {0} = 1 := by
  norm_num [deficit, reachableCapacity, incomingCapacity, d, c, u, Fin.sum_univ_two, min_def]

/-- Exercise 13.2, the answer's feasible integer plan attains the actual maximum of three.

Math Workspace anchor: h-344c3905f1040f15 -/
theorem optimal_integer_plan :
    FeasiblePlan d c u (fun l r => (integerPlan l r : ℝ)) ∧
      quantity (fun l r => (integerPlan l r : ℝ)) = 3 ∧
      ∀ y, FeasiblePlan d c u y → quantity y ≤ 3 := by
  refine ⟨⟨fun l r => ?_, fun l => ?_, fun r => ?_⟩, ?_, fun y hy => ?_⟩
  · fin_cases l <;> fin_cases r <;> norm_num [integerPlan, u]
  · fin_cases l <;> norm_num [integerPlan, d, Fin.sum_univ_two]
  · fin_cases r <;> norm_num [integerPlan, c, Fin.sum_univ_two]
  · norm_num [quantity, integerPlan, Fin.sum_univ_two]
  · have h := deficit_le_unshipped hy ({0} : Finset (Fin 2))
    rw [first_row_deficit.2] at h
    norm_num [demand, d, Fin.sum_univ_two] at h
    linarith

end ExerciseTwo

end MathLibrary.NetworkFlow.Transportation
