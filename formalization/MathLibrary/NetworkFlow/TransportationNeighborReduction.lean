import MathLibrary.NetworkFlow.TransportationExamples
import MathLibrary.NetworkFlow.TransportationSensitivity

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Transportation

section NeighborReduction

variable {L R : Type*} [Fintype R]

/-- Receivers with at least one positive-capacity route from a selected left vertex. -/
noncomputable def positiveNeighbors (u : L → R → ℝ) (A : Finset L) : Finset R := by
  classical
  exact Finset.univ.filter fun r => ∃ l ∈ A, 0 < u l r

/-- Large available routes reduce the capacitated bound to the weighted neighbor bound. -/
theorem reachableCapacity_eq_weighted_neighbors (c : R → ℝ) (u : L → R → ℝ) (A : Finset L)
    (hc : ∀ r, 0 ≤ c r) (hu : ∀ l r, 0 ≤ u l r)
    (hlarge : ∀ l r, 0 < u l r → c r ≤ u l r) :
    reachableCapacity c u A = ∑ r ∈ positiveNeighbors u A, c r := by
  classical
  simp only [reachableCapacity, positiveNeighbors, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : ∃ l ∈ A, 0 < u l r
  · obtain ⟨l, hl, hpos⟩ := hr
    have hsum : u l r ≤ incomingCapacity u A r := Finset.single_le_sum (fun i _ => hu i r) hl
    have he : min (c r) (incomingCapacity u A r) = c r := min_eq_left ((hlarge l r hpos).trans hsum)
    rw [he, if_pos ⟨l, hl, hpos⟩]
  · have hsum : incomingCapacity u A r = 0 :=
      Finset.sum_eq_zero fun l hl => le_antisymm (le_of_not_gt (fun h => hr ⟨l, hl, h⟩)) (hu l r)
    rw [hsum, min_eq_right (hc r), if_neg hr]

/-- When every existing route can supply any receiver, weighted neighbors alone characterize feasibility.

Math Workspace anchor: h-64208ceeeca29fa6 -/
theorem exists_full_plan_iff_weighted_neighbors [Fintype L] [DecidableEq L] [DecidableEq R]
    (d : L → ℝ) (c : R → ℝ) (u : L → R → ℝ)
    (hd : ∀ l, 0 ≤ d l) (hc : ∀ r, 0 ≤ c r) (hu : ∀ l r, 0 ≤ u l r)
    (hlarge : ∀ l r, 0 < u l r → ∀ j, c j ≤ u l r) :
    (∃ x, FeasiblePlan d c u x ∧ ∀ l, (∑ r, x l r) = d l) ↔
      ∀ A, (∑ l ∈ A, d l) ≤ ∑ r ∈ positiveNeighbors u A, c r := by
  rw [exists_full_plan_iff d c u hd hc hu]
  exact forall_congr' fun A => by
    rw [reachableCapacity_eq_weighted_neighbors c u A hc hu (fun l r h => hlarge l r h r)]

end NeighborReduction

namespace MainExample

def d : Fin 2 → ℝ := ![3, 2]
def c : Fin 2 → ℝ := ![2, 3]
def u : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, 3]]
def originalPlan : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, 1]]

/-- The four left subsets have the deficits displayed in the running example. -/
theorem deficits : deficit d c u ∅ = 0 ∧ deficit d c u {0} = 1 ∧
    deficit d c u {1} = -2 ∧ deficit d c u Finset.univ = 0 := by
  norm_num [deficit, reachableCapacity, incomingCapacity, d, c, u, Fin.sum_univ_two, min_def]

theorem first_row_has_two_neighbors : positiveNeighbors u {0} = Finset.univ := by
  classical
  ext r
  fin_cases r <;> norm_num [positiveNeighbors, u]

/-- The running example ships four units, with the first row certifying the one-unit deficit.

Math Workspace anchor: h-380790d14c05dbcf -/
theorem original_optimum : FeasiblePlan d c u originalPlan ∧ quantity originalPlan = 4 ∧
    ∀ y, FeasiblePlan d c u y → quantity y ≤ 4 := by
  refine ⟨⟨fun l r => ?_, fun l => ?_, fun r => ?_⟩, ?_, fun y hy => ?_⟩
  · fin_cases l <;> fin_cases r <;> norm_num [originalPlan, u]
  · fin_cases l <;> norm_num [originalPlan, d, Fin.sum_univ_two]
  · fin_cases r <;> norm_num [originalPlan, c, Fin.sum_univ_two]
  · norm_num [originalPlan, quantity, Fin.sum_univ_two]
  · have hb := deficit_le_unshipped hy ({0} : Finset (Fin 2))
    rw [deficits.2.1] at hb
    norm_num [demand, d, Fin.sum_univ_two] at hb
    linarith

/-- Expanding the first row's second route makes the remaining deficit `max (1 - delta) 0`.

Math Workspace anchor: h-80aa9528849ffc8e -/
theorem expand_first_row (delta : ℝ) (hdelta : 0 ≤ delta) :
    ∃ x, FeasiblePlan d c (increaseRouteCapacity u 0 1 delta) x ∧
      quantity x = 5 - max (1 - delta) 0 ∧
      ∀ y, FeasiblePlan d c (increaseRouteCapacity u 0 1 delta) y → quantity y ≤ quantity x := by
  let k := min delta 1
  let x : Fin 2 → Fin 2 → ℝ := ![![1, 1 + k], ![1, 1]]
  have hk₀ : 0 ≤ k := le_min hdelta zero_le_one
  have hk₁ : k ≤ 1 := min_le_right _ _
  have hk₂ : k ≤ delta := min_le_left _ _
  have hquantity : quantity x = 4 + k := by simp [quantity, x, Fin.sum_univ_two]; ring
  refine ⟨x, ⟨fun l r => ?_, fun l => ?_, fun r => ?_⟩, ?_, fun y hy => ?_⟩
  · fin_cases l <;> fin_cases r <;> constructor <;>
      norm_num [x, u, increaseRouteCapacity] <;> linarith
  · fin_cases l
    · norm_num [x, d, Fin.sum_univ_two]
      linarith
    · norm_num [x, d, Fin.sum_univ_two]
  · fin_cases r
    · norm_num [x, c, Fin.sum_univ_two]
    · norm_num [x, c, Fin.sum_univ_two]
      linarith
  · rw [hquantity]
    by_cases h : delta ≤ 1
    · simp [k, min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      ring
    · have hh := le_of_not_ge h
      norm_num [k, min_eq_right hh, max_eq_right (sub_nonpos.mpr hh)]
  · have h₀ := (hy.1 0 0).2
    have h₁ := (hy.1 0 1).2
    have h₂ := hy.2.1 0
    have h₃ := hy.2.1 1
    norm_num [u, d, increaseRouteCapacity, Fin.sum_univ_two] at h₀ h₁ h₂ h₃
    rw [hquantity]
    simp only [quantity, Fin.sum_univ_two]
    by_cases h : delta ≤ 1
    · simp only [k, min_eq_left h]
      linarith
    · simp only [k, min_eq_right (le_of_not_ge h)]
      linarith

/-- Expanding the second row's second route leaves the first row's deficit unchanged. -/
theorem expand_second_row_preserves_first_deficit (delta : ℝ) :
    deficit d c (increaseRouteCapacity u 1 1 delta) {0} = 1 := by
  norm_num [deficit, reachableCapacity, incomingCapacity, d, c, u, increaseRouteCapacity,
    Fin.sum_univ_two, min_def]

/-- Expanding the second row's second route leaves the one-unit optimum deficit unchanged.

Math Workspace anchor: h-80aa9528849ffc8e -/
theorem expand_second_row (delta : ℝ) (hdelta : 0 ≤ delta) :
    FeasiblePlan d c (increaseRouteCapacity u 1 1 delta) originalPlan ∧ quantity originalPlan = 4 ∧
      ∀ y, FeasiblePlan d c (increaseRouteCapacity u 1 1 delta) y → quantity y ≤ 4 := by
  have hx := original_optimum.1
  refine ⟨⟨fun l r => ?_, hx.2⟩, original_optimum.2.1, fun y hy => ?_⟩
  · refine ⟨(hx.1 l r).1, (hx.1 l r).2.trans (le_add_of_nonneg_right ?_)⟩
    by_cases h : l = 1 ∧ r = 1 <;> simp [h, hdelta]
  · have h₀ := (hy.1 0 0).2
    have h₁ := (hy.1 0 1).2
    have h₂ := hy.2.1 1
    norm_num [u, d, increaseRouteCapacity, Fin.sum_univ_two] at h₀ h₁ h₂
    simp only [quantity, Fin.sum_univ_two]
    linarith

end MainExample

end MathLibrary.NetworkFlow.Transportation
