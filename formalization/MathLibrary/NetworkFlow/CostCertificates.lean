import MathLibrary.NetworkFlow.FiniteNetwork
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Reduced-cost lower bounds for bounded feasible flows -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- The cost of an arc after adding the difference of its endpoint potentials.

Math Workspace anchor: h-2dbe16b2cec2d92f -/
def reduced_cost (cost : E → ℝ) (potential : V → ℝ) (e : E) : ℝ :=
  cost e + potential (G.tail e) - potential (G.head e)

/-- The two labelled directions of each original arc. Positivity of the residual capacity
selects the usable directions. -/
def cost_residual_network : Network V (E ⊕ E) where
  tail := Sum.elim G.tail G.head
  head := Sum.elim G.head G.tail

def cost_residual_capacity (lower upper f : E → ℝ) : E ⊕ E → ℝ :=
  Sum.elim (fun e => upper e - f e) (fun e => f e - lower e)

def cost_residual_price (cost : E → ℝ) : E ⊕ E → ℝ :=
  Sum.elim cost fun e => -cost e

/-- The sign conditions on original arcs associated with unused capacity in either direction. -/
def ReducedCostSigns (lower upper cost f : E → ℝ) (potential : V → ℝ) : Prop :=
  ∀ e, (f e < upper e → 0 ≤ G.reduced_cost cost potential e) ∧
    (lower e < f e → G.reduced_cost cost potential e ≤ 0)

private theorem reduced_cost_backward (cost : E → ℝ) (potential : V → ℝ) (e : E) :
    G.cost_residual_network.reduced_cost (cost_residual_price cost) potential (.inr e) =
      -G.reduced_cost cost potential e := by
  simp only [reduced_cost, cost_residual_network, cost_residual_price, Sum.elim_inr]
  ring

/-- Nonnegative reduced costs on all usable residual arcs are exactly the two original-arc signs.

Math Workspace anchor: h-2dbe16b2cec2d92f -/
theorem residual_reduced_costs_iff_signs (lower upper cost f : E → ℝ) (potential : V → ℝ) :
    (∀ a, 0 < cost_residual_capacity lower upper f a →
      0 ≤ G.cost_residual_network.reduced_cost (cost_residual_price cost) potential a) ↔
      G.ReducedCostSigns lower upper cost f potential := by
  constructor
  · intro h e
    refine ⟨fun hf => h (.inl e) (sub_pos.mpr hf), fun hf => ?_⟩
    have backward := h (.inr e) (sub_pos.mpr hf)
    rw [G.reduced_cost_backward] at backward
    exact neg_nonneg.mp backward
  · intro h a ha
    cases a with
    | inl e => exact (h e).1 (sub_pos.mp ha)
    | inr e =>
        rw [G.reduced_cost_backward]
        exact neg_nonneg.mpr ((h e).2 (sub_pos.mp ha))

variable [Fintype E] [DecidableEq V]

/-- A bounded feasible flow has the specified net supply at every vertex. -/
def FeasibleDemandFlow (lower upper : E → ℝ) (supply : V → ℝ) (f : E → ℝ) : Prop :=
  (∀ e, lower e ≤ f e ∧ f e ≤ upper e) ∧ ∀ v, G.divergence f v = supply v

/-- Total cost on all indexed original arcs. -/
def flow_cost (cost f : E → ℝ) : ℝ := ∑ e, cost e * f e

/-- The gap between the arc's reduced contribution and its least possible reduced contribution.

Math Workspace anchor: h-ed9ec61aefed84a1 -/
noncomputable def arc_cost_gap (lower upper price f : ℝ) : ℝ :=
  if 0 ≤ price then price * (f - lower) else (-price) * (upper - f)

private theorem arc_cost_gap_eq {lower upper price f : ℝ}
    (hl : lower ≤ f) (hu : f ≤ upper) :
    price * f - min (price * lower) (price * upper) =
      arc_cost_gap lower upper price f := by
  by_cases hp : 0 ≤ price
  · rw [min_eq_left (mul_le_mul_of_nonneg_left (hl.trans hu) hp), arc_cost_gap, if_pos hp]
    ring
  · rw [min_eq_right (mul_le_mul_of_nonpos_left (hl.trans hu) (le_of_not_ge hp)),
      arc_cost_gap, if_neg hp]
    ring

/-- Feasibility makes the gap on each individual arc nonnegative.

Math Workspace anchor: h-ed9ec61aefed84a1 -/
theorem arc_cost_gap_nonneg {lower upper price f : ℝ} (hl : lower ≤ f) (hu : f ≤ upper) :
    0 ≤ arc_cost_gap lower upper price f := by
  unfold arc_cost_gap
  split_ifs with hp
  · exact mul_nonneg hp (sub_nonneg.mpr hl)
  · exact mul_nonneg (neg_nonneg.mpr (le_of_not_ge hp)) (sub_nonneg.mpr hu)

variable [Fintype V]

/-- The uniform cost lower bound obtained by minimizing each reduced cost over its arc interval.

Math Workspace anchor: h-2dbe16b2cec2d92f -/
def dual_cost_bound (lower upper cost : E → ℝ) (supply potential : V → ℝ) : ℝ :=
  (∑ e, min (G.reduced_cost cost potential e * lower e)
      (G.reduced_cost cost potential e * upper e)) -
    ∑ v, potential v * supply v

private theorem weighted_endpoint_sum (endpoint : E → V) (potential : V → ℝ) (f : E → ℝ) :
    (∑ v, potential v * ∑ e, if endpoint e = v then f e else 0) =
      ∑ e, potential (endpoint e) * f e := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

/-- Reweighting by a vertex potential changes total cost by the pairing with net supply.

Math Workspace anchor: h-2dbe16b2cec2d92f -/
theorem sum_reduced_cost_eq (cost f : E → ℝ) (potential : V → ℝ) :
    (∑ e, G.reduced_cost cost potential e * f e) =
      flow_cost cost f + ∑ v, potential v * G.divergence f v := by
  have weighted_divergence :
      (∑ v, potential v * G.divergence f v) =
        (∑ e, potential (G.tail e) * f e) - ∑ e, potential (G.head e) * f e := by
    simp only [divergence, outflow, inflow, mul_sub, Finset.sum_sub_distrib]
    rw [weighted_endpoint_sum, weighted_endpoint_sum]
  simp only [reduced_cost, flow_cost, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, weighted_divergence]
  abel

/-- Cost minus the dual bound is the sum of the nonnegative per-arc gaps.

Math Workspace anchor: h-ed9ec61aefed84a1 -/
theorem flow_cost_sub_dual_eq_sum_gap {lower upper f : E → ℝ} {supply : V → ℝ}
    (hf : G.FeasibleDemandFlow lower upper supply f) (cost : E → ℝ) (potential : V → ℝ) :
    flow_cost cost f - G.dual_cost_bound lower upper cost supply potential =
      ∑ e, arc_cost_gap (lower e) (upper e) (G.reduced_cost cost potential e) (f e) := by
  have net := G.sum_reduced_cost_eq cost f potential
  simp_rw [hf.2] at net
  have per_arc :
      (∑ e, G.reduced_cost cost potential e * f e) -
        (∑ e, min (G.reduced_cost cost potential e * lower e)
          (G.reduced_cost cost potential e * upper e)) =
      ∑ e, arc_cost_gap (lower e) (upper e) (G.reduced_cost cost potential e) (f e) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => arc_cost_gap_eq (hf.1 e).1 (hf.1 e).2
  unfold dual_cost_bound
  linarith

/-- Every potential gives a lower bound on the cost of every feasible flow.

Math Workspace anchor: h-2dbe16b2cec2d92f -/
theorem dual_cost_bound_le_flow_cost {lower upper f : E → ℝ} {supply : V → ℝ}
    (hf : G.FeasibleDemandFlow lower upper supply f) (cost : E → ℝ) (potential : V → ℝ) :
    G.dual_cost_bound lower upper cost supply potential ≤ flow_cost cost f := by
  have nonnegative : 0 ≤ ∑ e, arc_cost_gap (lower e) (upper e)
      (G.reduced_cost cost potential e) (f e) :=
    Finset.sum_nonneg fun e _ => arc_cost_gap_nonneg (hf.1 e).1 (hf.1 e).2
  exact sub_nonneg.mp (G.flow_cost_sub_dual_eq_sum_gap hf cost potential ▸ nonnegative)

private theorem arc_cost_gap_eq_zero_of_signs {lower upper price f : ℝ}
    (hl : lower ≤ f) (hu : f ≤ upper) (above : f < upper → 0 ≤ price)
    (below : lower < f → price ≤ 0) : arc_cost_gap lower upper price f = 0 := by
  rcases lt_trichotomy price 0 with negative | zero | positive
  · have tight : f = upper := le_antisymm hu
      (le_of_not_gt fun h => (not_le_of_gt negative) (above h))
    simp [arc_cost_gap, not_le_of_gt negative, tight]
  · simp [arc_cost_gap, zero]
  · have tight : f = lower := le_antisymm
      (le_of_not_gt fun h => (not_le_of_gt positive) (below h)) hl
    simp [arc_cost_gap, positive.le, tight]

/-- A feasible flow satisfying the reduced-cost signs attains its potential's lower bound.

Math Workspace anchor: h-2dbe16b2cec2d92f -/
theorem flow_cost_eq_dual_of_reduced_cost_signs {lower upper cost f : E → ℝ}
    {supply potential : V → ℝ} (hf : G.FeasibleDemandFlow lower upper supply f)
    (signs : G.ReducedCostSigns lower upper cost f potential) :
    flow_cost cost f = G.dual_cost_bound lower upper cost supply potential := by
  apply sub_eq_zero.mp
  rw [G.flow_cost_sub_dual_eq_sum_gap hf]
  exact Finset.sum_eq_zero fun e _ =>
    arc_cost_gap_eq_zero_of_signs (hf.1 e).1 (hf.1 e).2 (signs e).1 (signs e).2

/-- Nonnegative reduced costs on the usable residual arcs certify a global minimum.

Math Workspace anchor: h-2dbe16b2cec2d92f -/
theorem optimal_of_residual_reduced_costs {lower upper cost f : E → ℝ}
    {supply potential : V → ℝ} (hf : G.FeasibleDemandFlow lower upper supply f)
    (signs : ∀ a, 0 < cost_residual_capacity lower upper f a →
      0 ≤ G.cost_residual_network.reduced_cost (cost_residual_price cost) potential a) :
    ∀ g, G.FeasibleDemandFlow lower upper supply g → flow_cost cost f ≤ flow_cost cost g := by
  have original := (G.residual_reduced_costs_iff_signs lower upper cost f potential).mp signs
  intro g hg
  exact (G.flow_cost_eq_dual_of_reduced_cost_signs hf original).trans_le
    (G.dual_cost_bound_le_flow_cost hg cost potential)

section ParallelArcs

/-- Two separately indexed parallel arcs, both directed from false to true.

Math Workspace anchor: h-ed9ec61aefed84a1 -/
def parallel_shipment_network : Network Bool Bool where
  tail _ := false
  head _ := true

def parallel_shipment_capacity (e : Bool) : ℝ := if e then 2 else 1

def parallel_shipment_cost (e : Bool) : ℝ := if e then 4 else 1

def parallel_shipment_supply (v : Bool) : ℝ := if v then -2 else 2

def parallel_shipment_potential (sink_price : ℝ) (v : Bool) : ℝ := if v then sink_price else 2

/-- One unit on each arc gives a feasible two-unit shipment.

Math Workspace anchor: h-ed9ec61aefed84a1 -/
theorem parallel_one_each_feasible :
    parallel_shipment_network.FeasibleDemandFlow (fun _ => 0) parallel_shipment_capacity
      parallel_shipment_supply (fun _ => 1) := by
  refine ⟨fun e => ?_, fun v => ?_⟩
  · cases e <;> norm_num [parallel_shipment_capacity]
  · cases v <;> norm_num [parallel_shipment_network, parallel_shipment_supply,
      divergence, outflow, inflow, Fintype.sum_bool]

/-- The potentials with sink prices five and six give reduced costs (-2,1) and (-3,0).

Math Workspace anchor: h-ed9ec61aefed84a1 -/
theorem parallel_reduced_costs :
    parallel_shipment_network.reduced_cost parallel_shipment_cost (parallel_shipment_potential 5)
        false = -2 ∧
    parallel_shipment_network.reduced_cost parallel_shipment_cost (parallel_shipment_potential 5)
        true = 1 ∧
    parallel_shipment_network.reduced_cost parallel_shipment_cost (parallel_shipment_potential 6)
        false = -3 ∧
    parallel_shipment_network.reduced_cost parallel_shipment_cost (parallel_shipment_potential 6)
        true = 0 := by
  norm_num [reduced_cost, parallel_shipment_network, parallel_shipment_cost,
    parallel_shipment_potential]

/-- The two potentials certify lower bounds of four and five, respectively.

Math Workspace anchor: h-ed9ec61aefed84a1 -/
theorem parallel_dual_bounds :
    parallel_shipment_network.dual_cost_bound (fun _ => 0) parallel_shipment_capacity
      parallel_shipment_cost parallel_shipment_supply (parallel_shipment_potential 5) = 4 ∧
    parallel_shipment_network.dual_cost_bound (fun _ => 0) parallel_shipment_capacity
      parallel_shipment_cost parallel_shipment_supply (parallel_shipment_potential 6) = 5 := by
  norm_num [dual_cost_bound, reduced_cost, parallel_shipment_network, parallel_shipment_capacity,
    parallel_shipment_cost, parallel_shipment_supply, parallel_shipment_potential,
    Fintype.sum_bool, min_def]

/-- The first potential has a unit gap, contributed entirely by the second arc.

Math Workspace anchor: h-ed9ec61aefed84a1 -/
theorem parallel_first_potential_arc_gaps :
    arc_cost_gap 0 (parallel_shipment_capacity false)
      (parallel_shipment_network.reduced_cost parallel_shipment_cost
        (parallel_shipment_potential 5) false) 1 = 0 ∧
    arc_cost_gap 0 (parallel_shipment_capacity true)
      (parallel_shipment_network.reduced_cost parallel_shipment_cost
        (parallel_shipment_potential 5) true) 1 = 1 := by
  rcases parallel_reduced_costs with ⟨hr0, hr1, _, _⟩
  norm_num [hr0, hr1, parallel_shipment_capacity, arc_cost_gap]

/-- One unit on each arc attains the second lower bound and realizes the minimum cost five.

Math Workspace anchor: h-ed9ec61aefed84a1 -/
theorem parallel_shipment_minimum_cost :
    IsLeast {value : ℝ | ∃ f, parallel_shipment_network.FeasibleDemandFlow
      (fun _ => 0) parallel_shipment_capacity parallel_shipment_supply f ∧
      flow_cost parallel_shipment_cost f = value} 5 := by
  refine ⟨⟨fun _ => 1, parallel_one_each_feasible, ?_⟩, ?_⟩
  · norm_num [flow_cost, parallel_shipment_cost, Fintype.sum_bool]
  · intro value h
    obtain ⟨f, hf, rfl⟩ := h
    exact parallel_dual_bounds.2.symm.trans_le
      (parallel_shipment_network.dual_cost_bound_le_flow_cost hf
        parallel_shipment_cost (parallel_shipment_potential 6))

end ParallelArcs

end MathLibrary.NetworkFlow.Network
