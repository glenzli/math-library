import MathLibrary.NetworkFlow.Transportation

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Transportation

variable {L R : Type*} [Fintype L] [Fintype R]
variable {d : L → ℝ} {c : R → ℝ} {u x : L → R → ℝ} {A : Finset L}

/-- The shipment from selected rows into each receiver obeys both capacity bounds. -/
theorem selected_quantity_le_receiver_bound (hx : FeasiblePlan d c u x) (A : Finset L) (r : R) :
    (∑ l ∈ A, x l r) ≤ min (c r) (incomingCapacity u A r) := by
  apply le_min
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun l _ _ => (hx.1 l r).1)).trans (hx.2.2 r)
  · exact Finset.sum_le_sum (fun l _ => (hx.1 l r).2)

/-- A tight subset whose demands are full attains the upper bound at every receiver.

Math Workspace anchor: h-c30f09e872c2db9f -/
theorem selected_quantity_eq_receiver_bound (hx : FeasiblePlan d c u x)
    (hrows : ∀ l ∈ A, (∑ r, x l r) = d l) (htight : (∑ l ∈ A, d l) = reachableCapacity c u A)
    (r : R) : (∑ l ∈ A, x l r) = min (c r) (incomingCapacity u A r) := by
  have he : (∑ j, ∑ l ∈ A, x l j) = reachableCapacity c u A := calc
    _ = ∑ l ∈ A, ∑ j, x l j := Finset.sum_comm
    _ = ∑ l ∈ A, d l := Finset.sum_congr rfl hrows
    _ = _ := htight
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => selected_quantity_le_receiver_bound hx A j)).mp he r
    (Finset.mem_univ r)

/-- If the receiving capacity is the tight bound, no row outside the subset ships there.

Math Workspace anchor: h-c30f09e872c2db9f -/
theorem outside_route_zero_of_tight_receiver [DecidableEq L] (hx : FeasiblePlan d c u x)
    (hrows : ∀ l ∈ A, (∑ r, x l r) = d l) (htight : (∑ l ∈ A, d l) = reachableCapacity c u A)
    {r : R} (hr : c r ≤ incomingCapacity u A r) {l : L} (hl : l ∉ A) : x l r = 0 := by
  have he := selected_quantity_eq_receiver_bound hx hrows htight r
  rw [min_eq_left hr] at he
  have hsplit := Finset.sum_sdiff (f := fun i => x i r) (Finset.subset_univ A)
  have houtside : (∑ i ∈ Finset.univ \ A, x i r) = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun i _ => (hx.1 i r).1)
    linarith [hx.2.2 r]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hx.1 i r).1)).mp houtside l (by simp [hl])

/-- If the incoming route capacity is the tight bound, every selected route into the receiver is full.

Math Workspace anchor: h-c30f09e872c2db9f -/
theorem route_full_of_tight_incoming_capacity (hx : FeasiblePlan d c u x)
    (hrows : ∀ l ∈ A, (∑ r, x l r) = d l) (htight : (∑ l ∈ A, d l) = reachableCapacity c u A)
    {r : R} (hr : incomingCapacity u A r ≤ c r) {l : L} (hl : l ∈ A) : x l r = u l r := by
  have he := selected_quantity_eq_receiver_bound hx hrows htight r
  rw [min_eq_right hr] at he
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ => (hx.1 i r).2)).mp he l hl

/-- Demands in Exercise 13.5. -/
def tightExampleDemand : Fin 2 → ℝ := ![3, 2]

/-- Receiving capacities in Exercise 13.5. -/
def tightExampleCapacity : Fin 2 → ℝ := ![2, 3]

/-- Route capacities in Exercise 13.5. -/
def tightExampleRoutes : Fin 2 → Fin 2 → ℝ := ![![3, 1], ![2, 3]]

/-- The complete plan given in the solution to Exercise 13.5. -/
def tightExamplePlan : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![0, 2]]

/-- Exercise 13.5, the displayed plan is feasible and meets every demand.

Math Workspace anchor: h-4e6cf006de56ee9e -/
theorem tight_example_plan :
    FeasiblePlan tightExampleDemand tightExampleCapacity tightExampleRoutes tightExamplePlan ∧
      ∀ l, (∑ r, tightExamplePlan l r) = tightExampleDemand l := by
  refine ⟨⟨fun l r => ?_, fun l => ?_, fun r => ?_⟩, fun l => ?_⟩
  · fin_cases l <;> fin_cases r <;> norm_num [tightExamplePlan, tightExampleRoutes]
  · fin_cases l <;> norm_num [tightExamplePlan, tightExampleDemand, Fin.sum_univ_two]
  · fin_cases r <;> norm_num [tightExamplePlan, tightExampleCapacity, Fin.sum_univ_two]
  · fin_cases l <;> norm_num [tightExamplePlan, tightExampleDemand, Fin.sum_univ_two]

/-- Exercise 13.5, tightness of the first row forces all four entries of every complete plan.

Math Workspace anchor: h-19d698b1e22b83ac -/
theorem tight_example_plan_unique {y : Fin 2 → Fin 2 → ℝ}
    (hy : FeasiblePlan tightExampleDemand tightExampleCapacity tightExampleRoutes y)
    (hrows : ∀ l, (∑ r, y l r) = tightExampleDemand l) : y = tightExamplePlan := by
  let A : Finset (Fin 2) := {0}
  have hA : (∑ l ∈ A, tightExampleDemand l) = reachableCapacity tightExampleCapacity tightExampleRoutes A := by
    norm_num [A, tightExampleDemand, tightExampleCapacity, tightExampleRoutes, reachableCapacity,
      incomingCapacity, Fin.sum_univ_two, min_def]
  have h0 : tightExampleCapacity 0 ≤ incomingCapacity tightExampleRoutes A 0 := by
    norm_num [A, tightExampleCapacity, tightExampleRoutes, incomingCapacity]
  have h1 : incomingCapacity tightExampleRoutes A 1 ≤ tightExampleCapacity 1 := by
    norm_num [A, tightExampleCapacity, tightExampleRoutes, incomingCapacity]
  have ha : y 0 0 = 2 := by
    have h := selected_quantity_eq_receiver_bound hy (fun l _ => hrows l) hA 0
    rw [min_eq_left h0] at h
    simpa [A, tightExampleCapacity] using h
  have hb : y 0 1 = 1 := by
    have h := route_full_of_tight_incoming_capacity hy (fun l _ => hrows l) hA h1 (l := 0) (by simp [A])
    exact h
  have hc : y 1 0 = 0 := outside_route_zero_of_tight_receiver hy (fun l _ => hrows l) hA h0 (by simp [A])
  have hd : y 1 1 = 2 := by
    have h := hrows 1
    rw [Fin.sum_univ_two, hc, zero_add] at h
    exact h
  funext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

end MathLibrary.NetworkFlow.Transportation
