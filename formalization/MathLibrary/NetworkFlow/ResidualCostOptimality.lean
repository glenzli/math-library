import MathLibrary.NetworkFlow.CostCertificates
import MathLibrary.NetworkFlow.LowerBoundCirculation
import MathLibrary.NetworkFlow.WeightedPathPotentials
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Basic

/-! # Negative residual cycles and potential certificates for real bounded flows -/

set_option autoImplicit false
set_option warningAsError true

open Quiver Filter
open scoped BigOperators Topology

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- A residual arrow retains its original label and direction and has strictly positive capacity. -/
@[reducible] def cost_residual_quiver (lower upper f : E → ℝ) : Quiver V where
  Hom s t := {a : E ⊕ E // 0 < cost_residual_capacity lower upper f a ∧
    G.cost_residual_network.tail a = s ∧ G.cost_residual_network.head a = t}

/-- A path in the graph of usable residual arrows. -/
abbrev CostResidualPath (lower upper f : E → ℝ) (s t : V) : Type _ :=
  @Quiver.Path V (G.cost_residual_quiver lower upper f) s t

/-- The sum of the prices of the labelled residual arrows in a path.

Math Workspace anchor: h-38cedf815566614a -/
def residual_path_cost {lower upper f : E → ℝ} {s t : V} (cost : E → ℝ)
    (p : G.CostResidualPath lower upper f s t) : ℝ :=
  @Path.addWeight V (G.cost_residual_quiver lower upper f) ℝ _
    (fun {_ _} a => cost_residual_price cost a.val) s t p

/-- All simple directed cycles in the actual residual graph have nonnegative cost.

Math Workspace anchor: h-38cedf815566614a -/
def ResidualCyclesNonnegative (lower upper cost f : E → ℝ) : Prop :=
  @NoNegativeCycles V (G.cost_residual_quiver lower upper f)
    (fun {_ _} a => cost_residual_price cost a.val)

/-- Unit update to the original arc amounts for a labelled residual direction. -/
def residual_unit_adjustment [DecidableEq E] : E ⊕ E → E → ℝ
  | .inl e => fun a => if a = e then 1 else 0
  | .inr e => fun a => if a = e then -1 else 0

/-- The sum of signed unit updates associated with the residual arrows in a path.

Math Workspace anchor: h-38cedf815566614a -/
def residual_path_adjustment [DecidableEq E] {lower upper f : E → ℝ} {s t : V}
    (p : G.CostResidualPath lower upper f s t) : E → ℝ :=
  @Path.addWeight V (G.cost_residual_quiver lower upper f) (E → ℝ) _
    (fun {_ _} a => residual_unit_adjustment a.val) s t p

/-- Appending a residual arrow adds its unit update to the path adjustment. -/
theorem residual_path_adjustment_cons [DecidableEq E] {lower upper f : E → ℝ} {s v w : V}
    (p : G.CostResidualPath lower upper f s v)
    (a : @Quiver.Hom V (G.cost_residual_quiver lower upper f) v w) :
    G.residual_path_adjustment (@Path.cons V (G.cost_residual_quiver lower upper f) s v w p a) =
      (fun e => G.residual_path_adjustment p e + residual_unit_adjustment a.val e) := by
  funext e
  simp [residual_path_adjustment]

section Push

variable [Fintype E] [DecidableEq E] [DecidableEq V]

private theorem sum_single_arc (e : E) (z : ℝ) (term : E → ℝ → ℝ) (h0 : ∀ a, term a 0 = 0) :
    (∑ a, term a (if a = e then z else 0)) = term e z := by
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
  · simp
  · intro a _ different
    simp [different, h0]

private theorem divergence_single (e : E) (z : ℝ) (v : V) :
    G.divergence (fun a => if a = e then z else 0) v =
      (if G.tail e = v then z else 0) - (if G.head e = v then z else 0) := by
  unfold divergence outflow inflow
  rw [sum_single_arc e z (fun a x => if G.tail a = v then x else 0) (by simp),
    sum_single_arc e z (fun a x => if G.head a = v then x else 0) (by simp)]

private theorem divergence_signed_arc (a : E ⊕ E) (v : V) :
    G.divergence (residual_unit_adjustment a) v =
      (if G.cost_residual_network.tail a = v then 1 else 0) -
        (if G.cost_residual_network.head a = v then 1 else 0) := by
  cases a with
  | inl e => exact G.divergence_single e 1 v
  | inr e =>
      change G.divergence (fun a => if a = e then -1 else 0) v =
        (if G.head e = v then 1 else 0) - (if G.tail e = v then 1 else 0)
      rw [G.divergence_single]
      by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;> simp [ht, hh]

private theorem cost_signed_arc (cost : E → ℝ) (a : E ⊕ E) :
    flow_cost cost (residual_unit_adjustment a) = cost_residual_price cost a := by
  cases a with
  | inl e =>
      change (∑ a, cost a * (if a = e then 1 else 0)) = cost e
      rw [sum_single_arc e 1 (fun a x => cost a * x) (by simp), mul_one]
  | inr e =>
      change (∑ a, cost a * (if a = e then -1 else 0)) = -cost e
      rw [sum_single_arc e (-1) (fun a x => cost a * x) (by simp), mul_neg, mul_one]

omit [Fintype E] in
private theorem sign_of_signed_arc {lower upper f : E → ℝ} {a : E ⊕ E}
    (active : 0 < cost_residual_capacity lower upper f a) :
    (∀ e, f e = lower e → 0 ≤ residual_unit_adjustment a e) ∧
      ∀ e, f e = upper e → residual_unit_adjustment a e ≤ 0 := by
  cases a with
  | inl e =>
      change 0 < upper e - f e at active
      constructor
      · intro x _
        by_cases same : x = e <;> norm_num [residual_unit_adjustment, same]
      · intro x full
        by_cases same : x = e
        · subst x
          rw [full, sub_self] at active
          exact (lt_irrefl 0 active).elim
        · simp [residual_unit_adjustment, same]
  | inr e =>
      change 0 < f e - lower e at active
      constructor
      · intro x empty
        by_cases same : x = e
        · subst x
          rw [empty, sub_self] at active
          exact (lt_irrefl 0 active).elim
        · simp [residual_unit_adjustment, same]
      · intro x _
        by_cases same : x = e <;> norm_num [residual_unit_adjustment, same]

/-- The change along a residual path has the path's endpoint divergences and obeys the signs at
all active arc bounds. Its linear cost is the path's residual cost.

Math Workspace anchor: h-38cedf815566614a -/
theorem residual_path_adjustment_spec {lower upper f : E → ℝ} {s t : V}
    (cost : E → ℝ) (p : G.CostResidualPath lower upper f s t) :
    let δ := G.residual_path_adjustment p
    (∀ e, f e = lower e → 0 ≤ δ e) ∧
    (∀ e, f e = upper e → δ e ≤ 0) ∧
    (∀ v, G.divergence δ v = (if s = v then 1 else 0) - (if t = v then 1 else 0)) ∧
    flow_cost cost δ = G.residual_path_cost cost p := by
  letI := G.cost_residual_quiver lower upper f
  induction p with
  | nil =>
      simp [residual_path_adjustment, residual_path_cost, divergence, outflow, inflow, flow_cost]
  | @cons v w p a ih =>
      obtain ⟨low, high, balance, price⟩ := ih
      obtain ⟨step_low, step_high⟩ := sign_of_signed_arc a.property.1
      have cost_step : G.residual_path_cost cost (p.cons a) =
          G.residual_path_cost cost p + cost_residual_price cost a.val := by
        simp [residual_path_cost]
      dsimp only
      rw [G.residual_path_adjustment_cons, cost_step]
      refine ⟨fun e h => add_nonneg (low e h) (step_low e h),
        fun e h => add_nonpos (high e h) (step_high e h), fun x => ?_, ?_⟩
      · have at_tail : G.cost_residual_network.tail a.val = v := a.property.2.1
        have at_head : G.cost_residual_network.head a.val = w := a.property.2.2
        rw [G.divergence_add, balance, G.divergence_signed_arc, at_tail, at_head]
        abel
      · simp only [flow_cost, mul_add, Finset.sum_add_distrib] at price ⊢
        rw [price]
        exact congrArg (G.residual_path_cost cost p + ·) (cost_signed_arc cost a.val)

omit [DecidableEq E] in
private theorem exists_feasible_positive_step {lower upper f δ : E → ℝ}
    (bounds : ∀ e, lower e ≤ f e ∧ f e ≤ upper e)
    (low : ∀ e, f e = lower e → 0 ≤ δ e)
    (high : ∀ e, f e = upper e → δ e ≤ 0) :
    ∃ r > 0, ∀ e, lower e ≤ f e + r * δ e ∧ f e + r * δ e ≤ upper e := by
  have positive : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have restricted (e : E) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      lower e ≤ f e + r * δ e ∧ f e + r * δ e ≤ upper e := by
    have continuous_arc : Continuous (fun r : ℝ => f e + r * δ e) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hl : ∀ᶠ r : ℝ in 𝓝[>] 0, lower e ≤ f e + r * δ e := by
      by_cases tight : lower e = f e
      · exact positive.mono fun r hr =>
          tight.le.trans (le_add_of_nonneg_right (mul_nonneg hr.le (low e tight.symm)))
      · have slack : lower e < f e := lt_of_le_of_ne (bounds e).1 tight
        have eventually_slack : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), lower e < f e + r * δ e :=
          continuousAt_const.eventually_lt continuous_arc.continuousAt (by simpa using slack)
        exact (eventually_slack.filter_mono nhdsWithin_le_nhds).mono fun _ hr => hr.le
    have hu : ∀ᶠ r : ℝ in 𝓝[>] 0, f e + r * δ e ≤ upper e := by
      by_cases tight : f e = upper e
      · exact positive.mono fun r hr =>
          (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr.le (high e tight))).trans tight.le
      · have slack : f e < upper e := lt_of_le_of_ne (bounds e).2 tight
        have eventually_slack : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), f e + r * δ e < upper e :=
          continuous_arc.continuousAt.eventually_lt continuousAt_const (by simpa using slack)
        exact (eventually_slack.filter_mono nhdsWithin_le_nhds).mono fun _ hr => hr.le
    exact hl.and hu
  exact (positive.and (Filter.eventually_all.mpr restricted)).exists

omit [DecidableEq E] in
private theorem divergence_scale (r : ℝ) (δ : E → ℝ) (v : V) :
    G.divergence (fun e => r * δ e) v = r * G.divergence δ v := by
  simp [divergence, outflow, inflow, mul_sub, Finset.mul_sum, mul_ite]

omit [DecidableEq E] in
private theorem cost_affine_change (cost f δ : E → ℝ) (r : ℝ) :
    flow_cost cost (fun e => f e + r * δ e) = flow_cost cost f + r * flow_cost cost δ := by
  unfold flow_cost
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- A closed residual path admits a real positive push preserving the entire net-supply vector and
all original arc bounds. The cost changes by the exact scalar multiple of its residual price.

Math Workspace anchor: h-38cedf815566614a -/
theorem exists_positive_closed_residual_push {lower upper f : E → ℝ} {supply : V → ℝ}
    (hf : G.FeasibleDemandFlow lower upper supply f) (cost : E → ℝ) {v : V}
    (p : G.CostResidualPath lower upper f v v) :
    ∃ r > 0,
      G.FeasibleDemandFlow lower upper supply (fun e => f e + r * G.residual_path_adjustment p e) ∧
      flow_cost cost (fun e => f e + r * G.residual_path_adjustment p e) =
        flow_cost cost f + r * G.residual_path_cost cost p := by
  obtain ⟨low, high, divergence, change_cost⟩ := G.residual_path_adjustment_spec cost p
  obtain ⟨r, positive, within⟩ := exists_feasible_positive_step hf.1 low high
  refine ⟨r, positive, ⟨within, fun x => ?_⟩, ?_⟩
  · rw [G.divergence_add, G.divergence_scale, divergence, sub_self, mul_zero, add_zero]
    exact hf.2 x
  · rw [cost_affine_change, change_cost]

/-- An optimal flow cannot have a negative-cost simple cycle in its usable residual network.

Math Workspace anchor: h-38cedf815566614a -/
theorem residual_cycles_nonnegative_of_optimal {lower upper f : E → ℝ} {supply : V → ℝ}
    (hf : G.FeasibleDemandFlow lower upper supply f) (cost : E → ℝ)
    (optimal : ∀ g, G.FeasibleDemandFlow lower upper supply g → flow_cost cost f ≤ flow_cost cost g) :
    G.ResidualCyclesNonnegative lower upper cost f := by
  intro v p _
  obtain ⟨r, hr, feasible, cost_change⟩ := G.exists_positive_closed_residual_push hf cost p
  have no_improvement := optimal _ feasible
  change 0 ≤ G.residual_path_cost cost p
  by_contra negative
  have strict := mul_neg_of_pos_of_neg hr (lt_of_not_ge negative)
  linarith

end Push

private theorem residual_potential_conditions_iff (lower upper cost f : E → ℝ)
    (potential : V → ℝ) :
    (letI := G.cost_residual_quiver lower upper f
     ∀ {v w : V} (a : v ⟶ w),
      0 ≤ cost_residual_price cost a.val + potential v - potential w) ↔
    (∀ a, 0 < cost_residual_capacity lower upper f a →
      0 ≤ G.cost_residual_network.reduced_cost (cost_residual_price cost) potential a) := by
  letI := G.cost_residual_quiver lower upper f
  constructor
  · intro h a active
    exact h ⟨a, active, rfl, rfl⟩
  · intro h v w a
    have reduced := h a.val a.property.1
    simpa only [reduced_cost, a.property.2.1, a.property.2.2] using reduced

variable [Fintype E] [Fintype V]

/-- The actual residual network has nonnegative directed cycles exactly when it admits a
potential with nonnegative reduced costs on every usable residual arrow.

Math Workspace anchor: h-2dbe16b2cec2d92f -/
theorem residual_cycles_nonnegative_iff_exists_potential (lower upper cost f : E → ℝ) :
    G.ResidualCyclesNonnegative lower upper cost f ↔
      ∃ potential : V → ℝ, ∀ a, 0 < cost_residual_capacity lower upper f a →
        0 ≤ G.cost_residual_network.reduced_cost (cost_residual_price cost) potential a := by
  letI := G.cost_residual_quiver lower upper f
  letI (v w : V) : Finite (v ⟶ w) := by
    change Finite {a : E ⊕ E // 0 < cost_residual_capacity lower upper f a ∧
      G.cost_residual_network.tail a = v ∧ G.cost_residual_network.head a = w}
    infer_instance
  let prices : ∀ {v w : V}, (v ⟶ w) → ℝ := fun a => cost_residual_price cost a.val
  change NoNegativeCycles prices ↔ _
  exact (exists_potential_iff_no_negative_cycles prices).symm.trans
    (exists_congr (G.residual_potential_conditions_iff lower upper cost f))

variable [DecidableEq E] [DecidableEq V]

/-- A feasible real bounded flow is minimum-cost exactly when its residual graph contains
no negative-cost directed cycle.

Math Workspace anchor: h-38cedf815566614a -/
theorem optimal_iff_residual_cycles_nonnegative {lower upper f : E → ℝ} {supply : V → ℝ}
    (hf : G.FeasibleDemandFlow lower upper supply f) (cost : E → ℝ) :
    (∀ g, G.FeasibleDemandFlow lower upper supply g → flow_cost cost f ≤ flow_cost cost g) ↔
      G.ResidualCyclesNonnegative lower upper cost f := by
  constructor
  · exact G.residual_cycles_nonnegative_of_optimal hf cost
  · intro h
    obtain ⟨potential, certificate⟩ :=
      (G.residual_cycles_nonnegative_iff_exists_potential lower upper cost f).mp h
    exact G.optimal_of_residual_reduced_costs hf certificate

/-- Every minimum-cost feasible real flow admits a potential certificate, and every such
certificate gives a global minimum.

Math Workspace anchor: h-2dbe16b2cec2d92f -/
theorem optimal_iff_exists_residual_potential {lower upper f : E → ℝ} {supply : V → ℝ}
    (hf : G.FeasibleDemandFlow lower upper supply f) (cost : E → ℝ) :
    (∀ g, G.FeasibleDemandFlow lower upper supply g → flow_cost cost f ≤ flow_cost cost g) ↔
      ∃ potential : V → ℝ, ∀ a, 0 < cost_residual_capacity lower upper f a →
        0 ≤ G.cost_residual_network.reduced_cost (cost_residual_price cost) potential a :=
  (G.optimal_iff_residual_cycles_nonnegative hf cost).trans
    (G.residual_cycles_nonnegative_iff_exists_potential lower upper cost f)

end MathLibrary.NetworkFlow.Network
