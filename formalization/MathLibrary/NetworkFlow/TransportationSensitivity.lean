import MathLibrary.NetworkFlow.Transportation

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow

namespace Network

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : Network V E)

/-- Add a capacity increment to one original arc. -/
def addArcCapacity [DecidableEq E] (cap : E → ℝ) (arc : E) (delta : ℝ) (e : E) : ℝ :=
  cap e + if e = arc then delta else 0

/-- A cut pays the increment exactly when the modified arc leaves the cut. -/
theorem cut_capacity_addArcCapacity [DecidableEq E] (cap : E → ℝ) (arc : E) (delta : ℝ)
    (S : Finset V) :
    G.cut_capacity (addArcCapacity cap arc delta) S =
      G.cut_capacity cap S + if arc ∈ G.leaving S then delta else 0 := by
  simp [cut_capacity, addArcCapacity, Finset.sum_add_distrib]

/-- A minimum value in an indicated class of source–sink cuts, with an attaining cut. -/
def IsMinimumCutCostOn (s t : V) (cap : E → ℝ) (inClass : Finset V → Prop) (cost : ℝ) : Prop :=
  (∃ S, s ∈ S ∧ t ∉ S ∧ inClass S ∧ G.cut_capacity cap S = cost) ∧
    ∀ S, s ∈ S → t ∉ S → inClass S → cost ≤ G.cut_capacity cap S

theorem exists_minimum_cut_cost_on [Fintype V] (s t : V) (cap : E → ℝ) (inClass : Finset V → Prop)
    (hne : ∃ S, s ∈ S ∧ t ∉ S ∧ inClass S) : ∃ cost, G.IsMinimumCutCostOn s t cap inClass cost := by
  classical
  let cuts := Finset.univ.filter (fun S => s ∈ S ∧ t ∉ S ∧ inClass S)
  have hmem (S : Finset V) : S ∈ cuts ↔ s ∈ S ∧ t ∉ S ∧ inClass S := by simp [cuts]
  obtain ⟨T, hs, ht, hT⟩ := hne
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image cuts (G.cut_capacity cap)
    ⟨T, (hmem T).mpr ⟨hs, ht, hT⟩⟩
  rcases (hmem S).mp hS with ⟨hss, hst, hsc⟩
  exact ⟨_, ⟨S, hss, hst, hsc, rfl⟩, fun U hsu htu hcu => hmin U ((hmem U).mpr ⟨hsu, htu, hcu⟩)⟩

/-- The two original minima give the new optimum of a network with one modified arc. -/
theorem flow_value_addArcCapacity [Fintype V] [DecidableEq E] {s t : V} (hst : s ≠ t)
    {cap f : E → ℝ} {arc : E} {delta stay cross : ℝ}
    (hstay : G.IsMinimumCutCostOn s t cap (fun S => arc ∉ G.leaving S) stay)
    (hcross : G.IsMinimumCutCostOn s t cap (fun S => arc ∈ G.leaving S) cross)
    (hf : G.IsMaximumFlow s t (addArcCapacity cap arc delta) f) :
    G.flow_value s f = min stay (cross + delta) := by
  apply le_antisymm
  · obtain ⟨A, ha, hat, haStay, hA⟩ := hstay.1
    obtain ⟨B, hb, hbt, hbCross, hB⟩ := hcross.1
    have hleA := G.flow_value_le_cut_capacity hf.1 ha hat
    have hleB := G.flow_value_le_cut_capacity hf.1 hb hbt
    rw [G.cut_capacity_addArcCapacity, if_neg haStay, add_zero, hA] at hleA
    rw [G.cut_capacity_addArcCapacity, if_pos hbCross, hB] at hleB
    exact le_min hleA hleB
  · let S := G.residual_source_set (addArcCapacity cap arc delta) f s
    obtain ⟨hS, heq⟩ := G.residual_source_set_of_maximum hst hf
    change G.IsMinimumCut s t (addArcCapacity cap arc delta) S at hS
    change G.flow_value s f = G.cut_capacity (addArcCapacity cap arc delta) S at heq
    rw [heq, G.cut_capacity_addArcCapacity]
    by_cases h : arc ∈ G.leaving S
    · rw [if_pos h]
      exact (min_le_right _ _).trans (by linarith [hcross.2 S hS.1 hS.2.1 h])
    · rw [if_neg h, add_zero]
      exact (min_le_left _ _).trans (hstay.2 S hS.1 hS.2.1 h)

/-- An original minimum cut avoiding the modified arc keeps the maximum unchanged. -/
theorem flow_value_eq_of_avoiding_minimum_cut [Fintype V] [DecidableEq E] {s t : V} (hst : s ≠ t)
    {cap f g : E → ℝ} {arc : E} {delta : ℝ} (hdelta : 0 ≤ delta)
    (hf : G.IsMaximumFlow s t cap f) (hg : G.IsMaximumFlow s t (addArcCapacity cap arc delta) g)
    {S : Finset V} (hS : G.IsMinimumCut s t cap S) (havoid : arc ∉ G.leaving S) :
    G.flow_value s g = G.flow_value s f := by
  have hval : G.flow_value s f = G.cut_capacity cap S := by
    obtain ⟨hmin, heq⟩ := G.residual_source_set_of_maximum hst hf
    exact le_antisymm (G.flow_value_le_cut_capacity hf.1 hS.1 hS.2.1)
      ((hS.2.2 _ hmin.1 hmin.2.1).trans_eq heq.symm)
  have hkeep : G.FeasibleFlow s t (addArcCapacity cap arc delta) f := by
    refine ⟨fun e => ⟨(hf.1.1 e).1, (hf.1.1 e).2.trans ?_⟩, hf.1.2⟩
    exact le_add_of_nonneg_right (ite_nonneg hdelta le_rfl)
  have hup := G.flow_value_le_cut_capacity hg.1 hS.1 hS.2.1
  rw [G.cut_capacity_addArcCapacity, if_neg havoid, add_zero, ← hval] at hup
  exact le_antisymm hup (hg.2 f hkeep)

end Network

namespace Transportation

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- Increase only the capacity of the specified middle route. -/
def increaseRouteCapacity (u : L → R → ℝ) (l : L) (r : R) (delta : ℝ) (i : L) (j : R) : ℝ :=
  u i j + if i = l ∧ j = r then delta else 0

omit [Fintype L] [Fintype R] in
theorem capacity_increaseRouteCapacity (d : L → ℝ) (c : R → ℝ) (u : L → R → ℝ)
    (l : L) (r : R) (delta : ℝ) :
    capacity d c (increaseRouteCapacity u l r delta) =
      Network.addArcCapacity (capacity d c u) (route l r) delta := by
  funext e
  rcases e with i | ⟨i, j⟩ | j <;>
    simp [capacity, increaseRouteCapacity, Network.addArcCapacity, route, Prod.mk.injEq]

@[simp] theorem route_mem_leaving_cutSide_iff (A : Finset L) (B : Finset R) (l : L) (r : R) :
    route l r ∈ (network (L := L) (R := R)).leaving (cutSide A B) ↔ l ∈ A ∧ r ∉ B := by
  simp [Network.leaving, network, route, left, right, cutSide]

/-- Both cut classes of a specified middle route have attained minimum costs. -/
theorem exists_cut_class_minima (d : L → ℝ) (c : R → ℝ) (u : L → R → ℝ) (l : L) (r : R) :
    ∃ stay cross,
      network.IsMinimumCutCostOn source sink (capacity d c u) (fun S => route l r ∉ network.leaving S) stay ∧
      network.IsMinimumCutCostOn source sink (capacity d c u) (fun S => route l r ∈ network.leaving S) cross := by
  obtain ⟨stay, hstay⟩ := network.exists_minimum_cut_cost_on source sink (capacity d c u)
    (fun S => route l r ∉ network.leaving S) ⟨cutSide ∅ ∅, by simp⟩
  obtain ⟨cross, hcross⟩ := network.exists_minimum_cut_cost_on source sink (capacity d c u)
    (fun S => route l r ∈ network.leaving S) ⟨cutSide {l} ∅, by simp⟩
  exact ⟨stay, cross, hstay, hcross⟩

/-- Maximum flow and a maximum plan are equivalent under the conserved extension. -/
theorem isMaximumFlow_planFlow_iff (d : L → ℝ) (c : R → ℝ) (u x : L → R → ℝ) :
    network.IsMaximumFlow source sink (capacity d c u) (planFlow x) ↔
      FeasiblePlan d c u x ∧ ∀ y, FeasiblePlan d c u y → quantity y ≤ quantity x := by
  constructor
  · intro hf
    refine ⟨(feasibleFlow_planFlow_iff d c u x).mp hf.1, fun y hy => ?_⟩
    rw [← flow_value_planFlow y, ← flow_value_planFlow x]
    exact hf.2 (planFlow y) ((feasibleFlow_planFlow_iff d c u y).mpr hy)
  · intro hx
    refine ⟨(feasibleFlow_planFlow_iff d c u x).mpr hx.1, fun f hf => ?_⟩
    let y := fun i j => f (route i j)
    have hy : planFlow y = f := planFlow_middle_eq hf
    rw [← hy, flow_value_planFlow y, flow_value_planFlow x]
    exact hx.2 y ((feasibleFlow_planFlow_iff d c u y).mp (hy ▸ hf))

/-- A single route increase gives the minimum of the unchanged and shifted cut costs.

Math Workspace anchor: h-e9c8580173f72365 -/
theorem exists_maximum_plan_increaseRouteCapacity (d : L → ℝ) (c : R → ℝ) (u : L → R → ℝ)
    (l : L) (r : R) (delta : ℝ) (hd : ∀ i, 0 ≤ d i) (hc : ∀ j, 0 ≤ c j) (hu : ∀ i j, 0 ≤ u i j)
    (hdelta : 0 ≤ delta) {stay cross : ℝ}
    (hstay : network.IsMinimumCutCostOn source sink (capacity d c u) (fun S => route l r ∉ network.leaving S) stay)
    (hcross : network.IsMinimumCutCostOn source sink (capacity d c u) (fun S => route l r ∈ network.leaving S) cross) :
    ∃ x, FeasiblePlan d c (increaseRouteCapacity u l r delta) x ∧ quantity x = min stay (cross + delta) ∧
      ∀ y, FeasiblePlan d c (increaseRouteCapacity u l r delta) y → quantity y ≤ quantity x := by
  let newRoutes := increaseRouteCapacity u l r delta
  have hcap (e : Arc L R) : 0 ≤ capacity d c newRoutes e := by
    rcases e with i | ⟨i, j⟩ | j
    · exact hd i
    · exact (hu i j).trans (le_add_of_nonneg_right (ite_nonneg hdelta le_rfl))
    · exact hc j
  obtain ⟨f, hf⟩ := network.exists_maximum_flow source sink (capacity d c newRoutes) hcap
  let x := fun i j => f (route i j)
  have heq : planFlow x = f := planFlow_middle_eq hf.1
  have hf' : network.IsMaximumFlow source sink (Network.addArcCapacity (capacity d c u) (route l r) delta) f := by
    rw [← capacity_increaseRouteCapacity]
    exact hf
  have hx := (isMaximumFlow_planFlow_iff d c newRoutes x).mp (heq ▸ hf)
  refine ⟨x, hx.1, ?_, hx.2⟩
  rw [← flow_value_planFlow, heq]
  exact network.flow_value_addArcCapacity (by simp [source, sink]) hstay hcross hf'

/-- The optimal shipped quantity stays the same if an original minimum cut avoids the expanded route.

Math Workspace anchor: h-e9c8580173f72365 -/
theorem quantity_eq_of_avoiding_minimum_cut {d : L → ℝ} {c : R → ℝ} {u x y : L → R → ℝ}
    (l : L) (r : R) (delta : ℝ) (hdelta : 0 ≤ delta)
    (hx : FeasiblePlan d c u x ∧ ∀ z, FeasiblePlan d c u z → quantity z ≤ quantity x)
    (hy : FeasiblePlan d c (increaseRouteCapacity u l r delta) y ∧
      ∀ z, FeasiblePlan d c (increaseRouteCapacity u l r delta) z → quantity z ≤ quantity y)
    {S : Finset (Vertex L R)} (hS : network.IsMinimumCut source sink (capacity d c u) S)
    (havoid : route l r ∉ network.leaving S) : quantity y = quantity x := by
  have hfx := (isMaximumFlow_planFlow_iff d c u x).mpr hx
  have hfy := (isMaximumFlow_planFlow_iff d c (increaseRouteCapacity u l r delta) y).mpr hy
  rw [capacity_increaseRouteCapacity] at hfy
  rw [← flow_value_planFlow y, ← flow_value_planFlow x]
  exact network.flow_value_eq_of_avoiding_minimum_cut (by simp [source, sink]) hdelta hfx hfy hS havoid

section Example

/-- Both the demands and receiver capacities in Exercise 13.4. -/
def sensitivityExampleTotals : Fin 2 → ℝ := ![2, 2]

/-- The unmodified route capacities in Exercise 13.4. -/
def sensitivityExampleRoutes : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![1, 0]]

private theorem example_original_plan :
    FeasiblePlan sensitivityExampleTotals sensitivityExampleTotals sensitivityExampleRoutes
      ![![2, 0], ![0, 0]] := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [sensitivityExampleRoutes]
  · fin_cases i <;> norm_num [sensitivityExampleTotals, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [sensitivityExampleTotals, Fin.sum_univ_two]

private theorem example_increased_plan :
    FeasiblePlan sensitivityExampleTotals sensitivityExampleTotals
      (increaseRouteCapacity sensitivityExampleRoutes 1 1 2) ![![2, 0], ![0, 2]] := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [sensitivityExampleRoutes, increaseRouteCapacity]
  · fin_cases i <;> norm_num [sensitivityExampleTotals, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [sensitivityExampleTotals, Fin.sum_univ_two]

/-- Exercise 13.4, the two original cut minima are `4` and `2`, respectively.

Math Workspace anchor: h-4d110fa4d4ea2e09 -/
theorem sensitivity_example_original_minima :
    (network.IsMinimumCutCostOn source sink (capacity sensitivityExampleTotals sensitivityExampleTotals sensitivityExampleRoutes)
      (fun S => route 1 1 ∉ network.leaving S) 4) ∧
    (network.IsMinimumCutCostOn source sink (capacity sensitivityExampleTotals sensitivityExampleTotals sensitivityExampleRoutes)
      (fun S => route 1 1 ∈ network.leaving S) 2) := by
  constructor
  · constructor
    · refine ⟨cutSide ∅ ∅, by simp, by simp, by simp, ?_⟩
      rw [cut_capacity_eq]
      norm_num [demand, sensitivityExampleTotals, incomingCapacity, Fin.sum_univ_two]
    · intro S hs ht havoid
      have h := network.flow_value_le_cut_capacity ((feasibleFlow_planFlow_iff _ _ _ _).mpr example_increased_plan) hs ht
      rw [flow_value_planFlow, capacity_increaseRouteCapacity, Network.cut_capacity_addArcCapacity,
        if_neg havoid, add_zero] at h
      norm_num [quantity, Fin.sum_univ_two] at h
      exact h
  · constructor
    · refine ⟨cutSide Finset.univ {0}, by simp, by simp, by simp, ?_⟩
      rw [cut_capacity_eq]
      norm_num [demand, sensitivityExampleTotals, sensitivityExampleRoutes, incomingCapacity, Fin.sum_univ_two]
    · intro S hs ht _
      have h := network.flow_value_le_cut_capacity ((feasibleFlow_planFlow_iff _ _ _ _).mpr example_original_plan) hs ht
      rw [flow_value_planFlow] at h
      norm_num [quantity, Fin.sum_univ_two] at h
      exact h

/-- Exercise 13.4, increasing the prescribed route by `delta` gives optimum `min 4 (2 + delta)`.

Math Workspace anchor: h-ffe300e4079474c9 -/
theorem sensitivity_example_optimum (delta : ℝ) (hdelta : 0 ≤ delta) :
    ∃ x, FeasiblePlan sensitivityExampleTotals sensitivityExampleTotals
        (increaseRouteCapacity sensitivityExampleRoutes 1 1 delta) x ∧ quantity x = min 4 (2 + delta) ∧
      ∀ y, FeasiblePlan sensitivityExampleTotals sensitivityExampleTotals
        (increaseRouteCapacity sensitivityExampleRoutes 1 1 delta) y → quantity y ≤ quantity x := by
  have hd (i : Fin 2) : 0 ≤ sensitivityExampleTotals i := by
    fin_cases i <;> norm_num [sensitivityExampleTotals]
  have hu (i j : Fin 2) : 0 ≤ sensitivityExampleRoutes i j := by
    fin_cases i <;> fin_cases j <;> norm_num [sensitivityExampleRoutes]
  exact exists_maximum_plan_increaseRouteCapacity _ _ _ 1 1 delta hd hd hu hdelta
    sensitivity_example_original_minima.1 sensitivity_example_original_minima.2

end Example

end Transportation

end MathLibrary.NetworkFlow
