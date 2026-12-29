import MathLibrary.NetworkFlow.FiniteNetwork

/-! # Eliminating lower bounds from a network circulation -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : Network V E)

/-- Arc bounds and conservation at every vertex of the original graph. -/
def FeasibleCirculation (lower upper f : E → ℝ) : Prop :=
  (∀ e, lower e ≤ f e ∧ f e ≤ upper e) ∧ ∀ v, G.divergence f v = 0

/-- Capacity still available after assigning the lower bound.

Math Workspace anchor: h-c02df02e72fef164 -/
def remaining_capacity (lower upper : E → ℝ) (e : E) : ℝ := upper e - lower e

/-- Additional net inflow needed at a vertex after assigning the lower bounds.

Math Workspace anchor: h-c02df02e72fef164 -/
def demand (lower : E → ℝ) (v : V) : ℝ := G.divergence lower v

private theorem sum_incident_add (endpoint : E → V) (f x : E → ℝ) (v : V) :
    (∑ e, if endpoint e = v then f e + x e else 0) =
      (∑ e, if endpoint e = v then f e else 0) + ∑ e, if endpoint e = v then x e else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : endpoint e = v <;> simp [h]

theorem divergence_add (f x : E → ℝ) (v : V) :
    G.divergence (fun e => f e + x e) v = G.divergence f v + G.divergence x v := by
  simp only [divergence, outflow, inflow, sum_incident_add]
  linarith

/-- Translating by the lower bounds gives the residual arc bounds and the vertex demands.

Math Workspace anchor: h-c02df02e72fef164 -/
theorem feasible_circulation_shift_iff (lower upper x : E → ℝ) :
    G.FeasibleCirculation lower upper (fun e => lower e + x e) ↔
      (∀ e, 0 ≤ x e ∧ x e ≤ remaining_capacity lower upper e) ∧
      ∀ v, G.inflow x v - G.outflow x v = G.demand lower v := by
  constructor
  · rintro ⟨bounds, balance⟩
    refine ⟨fun e => ⟨?_, ?_⟩, fun v => ?_⟩
    · linarith [(bounds e).1]
    · unfold remaining_capacity
      linarith [(bounds e).2]
    · have hv := balance v
      rw [G.divergence_add] at hv
      unfold demand divergence at *
      linarith
  · rintro ⟨bounds, balance⟩
    refine ⟨fun e => ⟨?_, ?_⟩, fun v => ?_⟩
    · linarith [(bounds e).1]
    · have h := (bounds e).2
      unfold remaining_capacity at h
      linarith
    · have hv := balance v
      rw [G.divergence_add]
      unfold demand divergence at *
      linarith

/-- Demand has zero total because each lower bound contributes at its two endpoints.

Math Workspace anchor: h-c02df02e72fef164 -/
theorem sum_demand_eq_zero [Fintype V] (lower : E → ℝ) :
    ∑ v, G.demand lower v = 0 :=
  G.sum_divergence_eq_zero lower

end MathLibrary.NetworkFlow.Network
