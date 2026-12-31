import MathLibrary.NetworkFlow.FreeArcDecomposition
import MathLibrary.NetworkFlow.MaxFlowMinCut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow

namespace Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : Network V E)

/-- Integral capacities give an integral maximum flow, with optimality against all real
feasible flows. The minimum cut fixes an integral value, so the existing bounded flow
vertex theorem applies with that value as the source supply. -/
theorem exists_integral_maximum_flow {s t : V} (hst : s ≠ t) (cap : E → ℤ)
    (hn : ∀ e, 0 ≤ cap e) :
    ∃ z : E → ℤ, G.IsMaximumFlow s t (fun e => (cap e : ℝ)) (fun e => (z e : ℝ)) := by
  classical
  obtain ⟨f, S, hf, _, equal⟩ := G.max_flow_min_cut_real hst (fun e => (cap e : ℝ))
    (fun e => by
      change (0 : ℝ) ≤ (cap e : ℝ)
      exact_mod_cast hn e)
  let value : ℤ := ∑ e ∈ G.leaving S, cap e
  have hvalue : G.flow_value s f = (value : ℝ) := by
    simpa [value, cut_capacity] using equal
  have hstBalance : G.flow_value s f + G.divergence f t = 0 := by
    calc
      _ = ∑ v ∈ ({s, t} : Finset V), G.divergence f v := by
        simp [flow_value, hst]
      _ = ∑ v, G.divergence f v := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        exact hf.1.2 v hv.1 hv.2
      _ = 0 := G.sum_divergence_eq_zero f
  let supply : V → ℤ := fun v => if v = s then value else if v = t then -value else 0
  have he : G.FeasibleDemandFlow (fun _ => 0) (fun e => (cap e : ℝ))
      (fun v => (supply v : ℝ)) f := by
    refine ⟨hf.1.1, fun v => ?_⟩
    by_cases hs : v = s
    · subst v
      simpa [supply, flow_value] using hvalue
    by_cases ht : v = t
    · subst v
      simp [supply, hst.symm]
      linarith
    · simpa [supply, hs, ht] using hf.1.2 v hs ht
  have hP : (G.flowPolytope (fun e => ((0 : ℤ) : ℝ)) (fun e => (cap e : ℝ))
      (fun v => (supply v : ℝ))).Nonempty := ⟨f, by simpa [flowPolytope] using he⟩
  obtain ⟨g, hg, _, z, hz⟩ := G.exists_integer_minimum_cost_vertex (fun _ => 0) cap supply
    hP (fun _ => 0)
  have hb : G.FeasibleDemandFlow (fun _ => 0) (fun e => (cap e : ℝ))
      (fun v => (supply v : ℝ)) g := by
    simpa [flowPolytope] using extremePoints_subset hg
  have hzg : (fun e => (z e : ℝ)) = g := funext hz
  refine ⟨z, ?_⟩
  rw [hzg]
  refine ⟨⟨hb.1, fun v hvs hvt => ?_⟩, fun q hq => ?_⟩
  · simpa [supply, hvs, hvt] using hb.2 v
  · have hgv : G.flow_value s g = (value : ℝ) := by
      simpa [supply, flow_value] using hb.2 s
    exact (hf.2 q hq).trans_eq (hvalue.trans hgv.symm)

end Network

namespace Transportation

variable {L R : Type*}

/-- The bipartite vertices are disjoint from both terminals. -/
abbrev Vertex (L R : Type*) := L ⊕ (R ⊕ Bool)

/-- The three layers of original arcs are separately indexed. -/
abbrev Arc (L R : Type*) := L ⊕ ((L × R) ⊕ R)

abbrev source : Vertex L R := .inr (.inr false)
abbrev sink : Vertex L R := .inr (.inr true)
abbrev left (l : L) : Vertex L R := .inl l
abbrev right (r : R) : Vertex L R := .inr (.inl r)
abbrev inlet (l : L) : Arc L R := .inl l
abbrev route (l : L) (r : R) : Arc L R := .inr (.inl (l, r))
abbrev outlet (r : R) : Arc L R := .inr (.inr r)

/-- The directed source–demand–receiver–sink network. -/
def network : Network (Vertex L R) (Arc L R) where
  tail
    | .inl _ => source
    | .inr (.inl (l, _)) => left l
    | .inr (.inr r) => right r
  head
    | .inl l => left l
    | .inr (.inl (_, r)) => right r
    | .inr (.inr _) => sink

/-- Assign the demand, route, and receiver capacities to the three layers. -/
def capacity {α : Type*} (d : L → α) (c : R → α) (u : L → R → α) : Arc L R → α
  | .inl l => d l
  | .inr (.inl (l, r)) => u l r
  | .inr (.inr r) => c r

variable [Fintype L] [Fintype R]

/-- A transportation plan satisfies the route, row, and column bounds. -/
def FeasiblePlan (d : L → ℝ) (c : R → ℝ) (u x : L → R → ℝ) : Prop :=
  (∀ l r, 0 ≤ x l r ∧ x l r ≤ u l r) ∧
  (∀ l, ∑ r, x l r ≤ d l) ∧ ∀ r, ∑ l, x l r ≤ c r

/-- Total shipped quantity. -/
def quantity (x : L → R → ℝ) : ℝ := ∑ l, ∑ r, x l r

/-- Total demand. -/
def demand (d : L → ℝ) : ℝ := ∑ l, d l

/-- Extend the middle layer uniquely by the row and column sums. -/
def planFlow (x : L → R → ℝ) : Arc L R → ℝ :=
  capacity (fun l => ∑ r, x l r) (fun r => ∑ l, x l r) x

section CutsAndFlows

variable [DecidableEq L] [DecidableEq R]

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem source_ne_sink : (source : Vertex L R) ≠ sink := by simp [source, sink]

private theorem divergence_left (f : Arc L R → ℝ) (l : L) :
    (network (L := L) (R := R)).divergence f (left l) = ∑ r, f (route l r) - f (inlet l) := by
  simp [Network.divergence, Network.outflow, Network.inflow, network, Fintype.sum_sum_type,
    Fintype.sum_prod_type, left, right, source, sink, inlet, route]
  calc
    _ = ∑ x, if x = l then ∑ r, f (route x r) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x = l <;> simp [h]
    _ = _ := by simp

private theorem divergence_right (f : Arc L R → ℝ) (r : R) :
    (network (L := L) (R := R)).divergence f (right r) = f (outlet r) - ∑ l, f (route l r) := by
  simp [Network.divergence, Network.outflow, Network.inflow, network, Fintype.sum_sum_type,
    Fintype.sum_prod_type_right, left, right, source, sink, outlet, route]
  calc
    _ = ∑ x, if x = r then ∑ l, f (route l x) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x = r <;> simp [h]
    _ = _ := by simp

private theorem flow_value_source (f : Arc L R → ℝ) :
    (network (L := L) (R := R)).flow_value source f = ∑ l, f (inlet l) := by
  simp [Network.flow_value, Network.divergence, Network.outflow, Network.inflow, network,
    Fintype.sum_sum_type, left, right, source, sink, inlet]

/-- A plan and its conserved extension obey exactly the same feasibility conditions. -/
theorem feasibleFlow_planFlow_iff (d : L → ℝ) (c : R → ℝ) (u x : L → R → ℝ) :
    network.FeasibleFlow source sink (capacity d c u) (planFlow x) ↔ FeasiblePlan d c u x := by
  constructor
  · intro h
    exact ⟨fun l r => h.1 (route l r), fun l => (h.1 (inlet l)).2, fun r => (h.1 (outlet r)).2⟩
  · intro h
    constructor
    · intro e
      rcases e with l | ⟨l, r⟩ | r
      · exact ⟨Finset.sum_nonneg (fun r _ => (h.1 l r).1), h.2.1 l⟩
      · exact h.1 l r
      · exact ⟨Finset.sum_nonneg (fun l _ => (h.1 l r).1), h.2.2 r⟩
    · intro v hs ht
      rcases v with l | r | terminal
      · simp [divergence_left, planFlow, capacity]
      · simp [divergence_right, planFlow, capacity]
      · cases terminal
        · exact (hs rfl).elim
        · exact (ht rfl).elim

/-- Conservation uniquely determines both external layers from the middle one. -/
theorem planFlow_middle_eq {d : L → ℝ} {c : R → ℝ} {u : L → R → ℝ} {f : Arc L R → ℝ}
    (h : network.FeasibleFlow source sink (capacity d c u) f) :
    planFlow (fun l r => f (route l r)) = f := by
  funext e
  rcases e with l | ⟨l, r⟩ | r
  · have hbal := h.2 (left l) (by simp [left, source]) (by simp [left, sink])
    exact sub_eq_zero.mp (divergence_left f l ▸ hbal)
  · rfl
  · have hbal := h.2 (right r) (by simp [right, source]) (by simp [right, sink])
    exact (sub_eq_zero.mp (divergence_right f r ▸ hbal)).symm

/-- Network flow value agrees with the total shipped quantity. -/
theorem flow_value_planFlow (x : L → R → ℝ) :
    network.flow_value source (planFlow x) = quantity x := by
  rw [flow_value_source]
  rfl

end CutsAndFlows

/-- The source side of a cut specified by its demand and receiver subsets. -/
noncomputable def cutSide (A : Finset L) (B : Finset R) : Finset (Vertex L R) := by
  classical
  exact Finset.univ.filter fun v =>
    match v with
    | .inl l => l ∈ A
    | .inr (.inl r) => r ∈ B
    | .inr (.inr terminal) => terminal = false

@[simp] theorem source_mem_cutSide (A : Finset L) (B : Finset R) :
    source ∈ cutSide A B := by simp [cutSide, source]

@[simp] theorem sink_not_mem_cutSide (A : Finset L) (B : Finset R) :
    sink ∉ cutSide A B := by simp [cutSide, sink]

private theorem exists_cutSide (S : Finset (Vertex L R)) (hs : source ∈ S) (ht : sink ∉ S) :
    ∃ (A : Finset L) (B : Finset R), S = cutSide A B := by
  classical
  refine ⟨Finset.univ.filter (fun l => left l ∈ S), Finset.univ.filter (fun r => right r ∈ S), ?_⟩
  ext v
  rcases v with l | r | terminal
  · simp [cutSide, left]
  · simp [cutSide, right]
  · cases terminal
    · simpa [cutSide, source] using hs
    · simpa [cutSide, sink] using ht

/-! The capacity charged to each receiver is the lesser of its own capacity
and the total capacity of the selected routes into it. -/

/-- Total capacity of routes from the selected demand vertices into a receiver. -/
def incomingCapacity (u : L → R → ℝ) (A : Finset L) (r : R) : ℝ := ∑ l ∈ A, u l r

/-- The total capacity available to a demand subset. -/
def reachableCapacity (c : R → ℝ) (u : L → R → ℝ) (A : Finset L) : ℝ :=
  ∑ r, min (c r) (incomingCapacity u A r)

/-- The signed deficit of a particular demand subset. -/
def deficit (d : L → ℝ) (c : R → ℝ) (u : L → R → ℝ) (A : Finset L) : ℝ :=
  (∑ l ∈ A, d l) - reachableCapacity c u A

omit [Fintype L] in
@[simp] theorem deficit_empty (d : L → ℝ) (c : R → ℝ) (u : L → R → ℝ)
    (hc : ∀ r, 0 ≤ c r) : deficit d c u ∅ = 0 := by
  simp [deficit, reachableCapacity, incomingCapacity, min_eq_right (hc _)]

/-- The largest signed deficit. The family of subsets contains the empty subset. -/
noncomputable def maxDeficit (d : L → ℝ) (c : R → ℝ) (u : L → R → ℝ) : ℝ :=
  Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ (deficit d c u)

theorem deficit_le_maxDeficit (d : L → ℝ) (c : R → ℝ) (u : L → R → ℝ) (A : Finset L) :
    deficit d c u A ≤ maxDeficit d c u := Finset.le_sup' (deficit d c u) (Finset.mem_univ A)

theorem exists_maxDeficit (d : L → ℝ) (c : R → ℝ) (u : L → R → ℝ) :
    ∃ A, maxDeficit d c u = deficit d c u A := by
  obtain ⟨A, _, hA⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.mem_univ _⟩ (deficit d c u)
  exact ⟨A, hA⟩

theorem maxDeficit_eq_zero_iff (d : L → ℝ) (c : R → ℝ) (u : L → R → ℝ)
    (hc : ∀ r, 0 ≤ c r) :
    maxDeficit d c u = 0 ↔ ∀ A, (∑ l ∈ A, d l) ≤ reachableCapacity c u A := by
  constructor
  · intro h A
    exact sub_nonpos.mp ((deficit_le_maxDeficit d c u A).trans_eq h)
  · intro h
    obtain ⟨A, hA⟩ := exists_maxDeficit d c u
    have hupper : maxDeficit d c u ≤ 0 := hA.trans_le (sub_nonpos.mpr (h A))
    have hlower : 0 ≤ maxDeficit d c u := by
      simpa only [deficit_empty d c u hc] using deficit_le_maxDeficit d c u (∅ : Finset L)
    exact le_antisymm hupper hlower

omit [Fintype L] [Fintype R] in
private theorem capacity_nonneg {α : Type*} [Preorder α] [Zero α]
    {d : L → α} {c : R → α} {u : L → R → α}
    (hd : ∀ l, 0 ≤ d l) (hc : ∀ r, 0 ≤ c r) (hu : ∀ l r, 0 ≤ u l r) :
    ∀ e, 0 ≤ capacity d c u e := by
  intro e
  rcases e with l | ⟨l, r⟩ | r
  · exact hd l
  · exact hu l r
  · exact hc r

section Hall

variable [DecidableEq L] [DecidableEq R]

/-- The cut pays for excluded demand vertices and independently for each receiver. -/
theorem cut_capacity_eq (d : L → ℝ) (c : R → ℝ) (u : L → R → ℝ)
    (A : Finset L) (B : Finset R) :
    network.cut_capacity (capacity d c u) (cutSide A B) =
      demand d - (∑ l ∈ A, d l) + ∑ r, if r ∈ B then c r else incomingCapacity u A r := by
  have hA : Finset.univ.filter (fun l => l ∈ A) = A := by ext l; simp
  have hexcluded : (∑ l, if l ∉ A then d l else 0) = demand d - ∑ l ∈ A, d l := by
    have hpartition := Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => l ∈ A) d
    rw [hA, Finset.sum_filter] at hpartition
    unfold demand
    linarith
  have hroute (r : R) :
      (∑ l, if l ∈ A ∧ r ∉ B then u l r else 0) =
        if r ∈ B then 0 else incomingCapacity u A r := by
    by_cases hr : r ∈ B
    · simp [hr]
    · simp [hr, incomingCapacity]
  calc
    _ = (∑ l, if l ∉ A then d l else 0) +
        ((∑ r, if r ∈ B then 0 else incomingCapacity u A r) + ∑ r, if r ∈ B then c r else 0) := by
      simp [Network.cut_capacity, Network.leaving, Finset.sum_filter, Fintype.sum_sum_type,
        Fintype.sum_prod_type_right, network, capacity, cutSide, left, right, source, sink, hroute]
    _ = _ := by
      rw [hexcluded, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r ∈ B <;> simp [hr]

/-- Among the cuts with left side `A`, the minimum is total demand minus its deficit. -/
theorem minimum_cut_for_subset (d : L → ℝ) (c : R → ℝ) (u : L → R → ℝ) (A : Finset L) :
    (∀ B, demand d - deficit d c u A ≤ network.cut_capacity (capacity d c u) (cutSide A B)) ∧
      ∃ B, network.cut_capacity (capacity d c u) (cutSide A B) = demand d - deficit d c u A := by
  classical
  constructor
  · intro B
    rw [cut_capacity_eq]
    have h : reachableCapacity c u A ≤ ∑ r, if r ∈ B then c r else incomingCapacity u A r :=
      Finset.sum_le_sum fun r _ => by
        by_cases hr : r ∈ B <;> simp [hr]
    unfold deficit
    linarith
  · let B := Finset.univ.filter (fun r => c r ≤ incomingCapacity u A r)
    have h : (∑ r, if r ∈ B then c r else incomingCapacity u A r) = reachableCapacity c u A := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : c r ≤ incomingCapacity u A r
      · simp [B, hr]
      · simp [B, hr, min_eq_right (le_of_not_ge hr)]
    refine ⟨B, ?_⟩
    rw [cut_capacity_eq, h]
    unfold deficit
    ring

private theorem optimal_flow_value_eq {d : L → ℝ} {c : R → ℝ} {u : L → R → ℝ} {f : Arc L R → ℝ}
    (hf : network.IsMaximumFlow source sink (capacity d c u) f) :
    network.flow_value source f = demand d - maxDeficit d c u := by
  obtain ⟨hS, hval⟩ := network.residual_source_set_of_maximum source_ne_sink hf
  obtain ⟨A, B, hside⟩ := exists_cutSide _ hS.1 hS.2.1
  apply le_antisymm
  · obtain ⟨A', hA'⟩ := exists_maxDeficit d c u
    obtain ⟨B', hB'⟩ := (minimum_cut_for_subset d c u A').2
    rw [hA', ← hB']
    exact network.flow_value_le_cut_capacity hf.1 (source_mem_cutSide A' B') (sink_not_mem_cutSide A' B')
  · have hl := (minimum_cut_for_subset d c u A).1 B
    rw [hval, hside]
    exact (sub_le_sub_left (deficit_le_maxDeficit d c u A) _).trans hl

/-- Theorem 13.1, real optimum attained with the exact maximum-deficit formula.

Math Workspace anchor: h-0e93ba3dcdf9837d -/
theorem exists_maximum_plan (d : L → ℝ) (c : R → ℝ) (u : L → R → ℝ)
    (hd : ∀ l, 0 ≤ d l) (hc : ∀ r, 0 ≤ c r) (hu : ∀ l r, 0 ≤ u l r) :
    ∃ x, FeasiblePlan d c u x ∧ quantity x = demand d - maxDeficit d c u ∧
      ∀ y, FeasiblePlan d c u y → quantity y ≤ quantity x := by
  obtain ⟨f, hf⟩ := network.exists_maximum_flow source sink (capacity d c u) (capacity_nonneg hd hc hu)
  let x := fun l r => f (route l r)
  have heq : planFlow x = f := planFlow_middle_eq hf.1
  refine ⟨x, (feasibleFlow_planFlow_iff d c u x).mp (heq ▸ hf.1), ?_, fun y hy => ?_⟩
  · rw [← flow_value_planFlow, heq]
    exact optimal_flow_value_eq hf
  · rw [← flow_value_planFlow, ← flow_value_planFlow (x := x), heq]
    exact hf.2 (planFlow y) ((feasibleFlow_planFlow_iff d c u y).mpr hy)

omit [DecidableEq L] [DecidableEq R] in
/-- A feasible plan ships the total demand precisely when every row is full. -/
theorem quantity_eq_demand_iff {d : L → ℝ} {c : R → ℝ} {u x : L → R → ℝ}
    (hx : FeasiblePlan d c u x) : quantity x = demand d ↔ ∀ l, (∑ r, x l r) = d l := by
  simpa [quantity, demand] using Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun l _ => hx.2.1 l)

/-- Theorem 13.1, all demand is met exactly when every capacitated Hall inequality holds.

Math Workspace anchor: h-0e93ba3dcdf9837d -/
theorem exists_full_plan_iff (d : L → ℝ) (c : R → ℝ) (u : L → R → ℝ)
    (hd : ∀ l, 0 ≤ d l) (hc : ∀ r, 0 ≤ c r) (hu : ∀ l r, 0 ≤ u l r) :
    (∃ x, FeasiblePlan d c u x ∧ ∀ l, (∑ r, x l r) = d l) ↔
      ∀ A, (∑ l ∈ A, d l) ≤ reachableCapacity c u A := by
  obtain ⟨x, hx, hvalue, hopt⟩ := exists_maximum_plan d c u hd hc hu
  constructor
  · rintro ⟨y, hy, hrows⟩ A
    have hle := hopt y hy
    rw [(quantity_eq_demand_iff hy).mpr hrows, hvalue] at hle
    have hA := deficit_le_maxDeficit d c u A
    unfold deficit at hA
    linarith
  · intro h
    refine ⟨x, hx, (quantity_eq_demand_iff hx).mp ?_⟩
    simp [hvalue, (maxDeficit_eq_zero_iff d c u hc).mpr h]

/-- Theorem 13.1, integer capacities admit an integral plan attaining the real optimum.

Math Workspace anchor: h-0e93ba3dcdf9837d -/
theorem exists_integral_maximum_plan (d : L → ℤ) (c : R → ℤ) (u : L → R → ℤ)
    (hd : ∀ l, 0 ≤ d l) (hc : ∀ r, 0 ≤ c r) (hu : ∀ l r, 0 ≤ u l r) :
    ∃ z : L → R → ℤ,
      FeasiblePlan (fun l => (d l : ℝ)) (fun r => (c r : ℝ)) (fun l r => (u l r : ℝ))
        (fun l r => (z l r : ℝ)) ∧
      quantity (fun l r => (z l r : ℝ)) = demand (fun l => (d l : ℝ)) -
        maxDeficit (fun l => (d l : ℝ)) (fun r => (c r : ℝ)) (fun l r => (u l r : ℝ)) := by
  obtain ⟨f, hf⟩ := network.exists_integral_maximum_flow source_ne_sink (capacity d c u)
    (capacity_nonneg hd hc hu)
  have hcap : (fun e => (capacity (α := ℤ) d c u e : ℝ)) =
      capacity (fun l => (d l : ℝ)) (fun r => (c r : ℝ)) (fun l r => (u l r : ℝ)) := by
    funext e
    rcases e with l | ⟨l, r⟩ | r <;> rfl
  rw [hcap] at hf
  let z := fun l r => f (route l r)
  have heq : planFlow (fun l r => (z l r : ℝ)) = fun e => (f e : ℝ) := planFlow_middle_eq hf.1
  refine ⟨z, (feasibleFlow_planFlow_iff _ _ _ _).mp (heq ▸ hf.1), ?_⟩
  rw [← flow_value_planFlow, heq]
  exact optimal_flow_value_eq hf

omit [DecidableEq L] [DecidableEq R] in
/-- A feasible plan whose value equals total receiver capacity fills every receiver. -/
theorem columns_full_of_quantity_eq {d : L → ℝ} {c : R → ℝ} {u x : L → R → ℝ}
    (hx : FeasiblePlan d c u x) (h : quantity x = ∑ r, c r) :
    ∀ r, (∑ l, x l r) = c r := by
  have he : (∑ r, ∑ l, x l r) = ∑ r, c r := (Finset.sum_comm (s := Finset.univ)).trans h
  exact fun r => (Finset.sum_eq_sum_iff_of_le (fun i _ => hx.2.2 i)).mp he r (Finset.mem_univ r)

/-- Exercise 13.3, equal totals and the capacitated Hall condition give exact row and column sums.

Math Workspace anchor: h-b1d1670b07753d92 -/
theorem exists_balanced_plan (d : L → ℝ) (c : R → ℝ) (u : L → R → ℝ)
    (hd : ∀ l, 0 ≤ d l) (hc : ∀ r, 0 ≤ c r) (hu : ∀ l r, 0 ≤ u l r)
    (hbalance : demand d = ∑ r, c r) (hHall : ∀ A, (∑ l ∈ A, d l) ≤ reachableCapacity c u A) :
    ∃ x, FeasiblePlan d c u x ∧ (∀ l, (∑ r, x l r) = d l) ∧ ∀ r, (∑ l, x l r) = c r := by
  obtain ⟨x, hx, hrows⟩ := (exists_full_plan_iff d c u hd hc hu).mpr hHall
  exact ⟨x, hx, hrows, columns_full_of_quantity_eq hx (((quantity_eq_demand_iff hx).mpr hrows).trans hbalance)⟩

/-- Exercise 13.3, equal integer totals admit a plan with every row and column full in integers.

Math Workspace anchor: h-b1d1670b07753d92 -/
theorem exists_integral_balanced_plan (d : L → ℤ) (c : R → ℤ) (u : L → R → ℤ)
    (hd : ∀ l, 0 ≤ d l) (hc : ∀ r, 0 ≤ c r) (hu : ∀ l r, 0 ≤ u l r)
    (hbalance : (∑ l, d l) = ∑ r, c r)
    (hHall : ∀ A, (∑ l ∈ A, (d l : ℝ)) ≤ reachableCapacity (fun r => (c r : ℝ)) (fun l r => (u l r : ℝ)) A) :
    ∃ z : L → R → ℤ, (∀ l r, 0 ≤ z l r ∧ z l r ≤ u l r) ∧
      (∀ l, (∑ r, z l r) = d l) ∧ ∀ r, (∑ l, z l r) = c r := by
  obtain ⟨z, hz, hvalue⟩ := exists_integral_maximum_plan d c u hd hc hu
  have hcR (r : R) : (0 : ℝ) ≤ (c r : ℝ) := by exact_mod_cast hc r
  have hzmax := (maxDeficit_eq_zero_iff _ _ _ hcR).mpr hHall
  rw [hzmax, sub_zero] at hvalue
  have hrows := (quantity_eq_demand_iff hz).mp hvalue
  have hb : demand (fun l => (d l : ℝ)) = ∑ r, (c r : ℝ) := by
    change (∑ l, (d l : ℝ)) = ∑ r, (c r : ℝ)
    rw [← Int.cast_sum, ← Int.cast_sum, hbalance]
  have hcols := columns_full_of_quantity_eq hz (hvalue.trans hb)
  refine ⟨z, fun l r => ⟨?_, ?_⟩, fun l => ?_, fun r => ?_⟩
  · have h : (0 : ℝ) ≤ (z l r : ℝ) := (hz.1 l r).1
    exact_mod_cast h
  · have h : (z l r : ℝ) ≤ (u l r : ℝ) := (hz.1 l r).2
    exact_mod_cast h
  · exact_mod_cast hrows l
  · exact_mod_cast hcols r

end Hall

/-- Exercise 13.3, the solution's integer witness has rows `(2,1)` and `(0,1)`.

Math Workspace anchor: h-81c9193875501cf8 -/
theorem balanced_plan_example :
    let d : Fin 2 → ℤ := ![3, 1]
    let c : Fin 2 → ℤ := ![2, 2]
    let u : Fin 2 → Fin 2 → ℤ := ![![2, 1], ![1, 1]]
    let x : Fin 2 → Fin 2 → ℤ := ![![2, 1], ![0, 1]]
    (∀ l r, 0 ≤ x l r ∧ x l r ≤ u l r) ∧
      (∀ l, (∑ r, x l r) = d l) ∧ ∀ r, (∑ l, x l r) = c r := by
  dsimp
  refine ⟨fun l r => ?_, fun l => ?_, fun r => ?_⟩
  · fin_cases l <;> fin_cases r <;> norm_num
  · fin_cases l <;> norm_num [Fin.sum_univ_two]
  · fin_cases r <;> norm_num [Fin.sum_univ_two]

end Transportation

end MathLibrary.NetworkFlow
