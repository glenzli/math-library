import MathLibrary.NetworkFlow.ShortestAugmentation

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- A positive residual label whose endpoints advance one finite old layer, up to the sink layer.

Math Workspace anchor: h-eccc4492f1a06858 -/
def LayeredResidualArc (cap f : E → ℝ) (s : V) (L : ℕ) (a : E ⊕ E) : Prop :=
  0 < cost_residual_capacity (fun _ => 0) cap f a ∧ ∃ k : ℕ,
  G.residual_distance cap f s (G.cost_residual_network.tail a) = (k : ℕ∞) ∧
  G.residual_distance cap f s (G.cost_residual_network.head a) = ((k + 1 : ℕ) : ℕ∞) ∧
  k + 1 ≤ L

/-- A step on an old layer arc with strictly positive capacity still unused by the phase flow.

Math Workspace anchor: h-eccc4492f1a06858 -/
def LayerSlackStep (cap f : E → ℝ) (s : V) (L : ℕ) (g : E ⊕ E → ℝ) (v w : V) : Prop :=
  ∃ a : E ⊕ E, G.LayeredResidualArc cap f s L a ∧
    G.cost_residual_network.tail a = v ∧ G.cost_residual_network.head a = w ∧
    g a < cost_residual_capacity (fun _ => 0) cap f a

variable [Fintype E] [DecidableEq V]

/-- A feasible flow on the old layer arcs is blocking when no old layer path has slack on every arc.

Math Workspace anchor: h-eccc4492f1a06858 -/
structure LayerBlockingFlow (cap f : E → ℝ) (s t : V) (L : ℕ) (g : E ⊕ E → ℝ) : Prop where
  bounds : ∀ a, 0 ≤ g a ∧ g a ≤ cost_residual_capacity (fun _ => 0) cap f a
  support : ∀ a, ¬ G.LayeredResidualArc cap f s L a → g a = 0
  balance : ∀ v, v ≠ s → v ≠ t → G.cost_residual_network.divergence g v = 0
  blocked : ¬ Relation.ReflTransGen (G.LayerSlackStep cap f s L g) s t

/-- Apply the labelled phase flow by adding forward uses and subtracting reverse uses.

Math Workspace anchor: h-0a7d1e85f43bccf7 -/
def applyLayerFlow (f : E → ℝ) (g : E ⊕ E → ℝ) : E → ℝ :=
  fun e => f e + (g (.inl e) - g (.inr e))

private theorem net_label_divergence (g : E ⊕ E → ℝ) (v : V) :
    G.cost_residual_network.divergence g v =
      G.divergence (fun e => g (.inl e) - g (.inr e)) v := by
  have hsum (endpoint : E → V) :
      (∑ e, if endpoint e = v then g (.inl e) - g (.inr e) else 0) =
        (∑ e, if endpoint e = v then g (.inl e) else 0) -
        (∑ e, if endpoint e = v then g (.inr e) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : endpoint e = v <;> simp [he]
  simp only [divergence, outflow, inflow, cost_residual_network, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  rw [hsum G.tail, hsum G.head]
  let outForward := ∑ e, if G.tail e = v then g (.inl e) else 0
  let inForward := ∑ e, if G.head e = v then g (.inl e) else 0
  let outBackward := ∑ e, if G.tail e = v then g (.inr e) else 0
  let inBackward := ∑ e, if G.head e = v then g (.inr e) else 0
  change (outForward + inBackward) - (inForward + outBackward) =
    (outForward - outBackward) - (inForward - inBackward)
  ring

/-- A blocking phase, interpreted on the original arcs, preserves feasibility.

Math Workspace anchor: h-0a7d1e85f43bccf7 -/
theorem applyLayerFlow_feasible {cap f : E → ℝ} {s t : V} {L : ℕ} {g : E ⊕ E → ℝ}
    (hf : G.FeasibleFlow s t cap f) (hg : G.LayerBlockingFlow cap f s t L g) :
    G.FeasibleFlow s t cap (applyLayerFlow f g) := by
  refine ⟨?_, fun v hvs hvt => ?_⟩
  · intro e
    have h₁ : 0 ≤ g (.inl e) ∧ g (.inl e) ≤ cap e - f e := hg.bounds (.inl e)
    have h₂ : 0 ≤ g (.inr e) ∧ g (.inr e) ≤ f e - 0 := hg.bounds (.inr e)
    change 0 ≤ f e + (g (.inl e) - g (.inr e)) ∧ f e + (g (.inl e) - g (.inr e)) ≤ cap e
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · unfold applyLayerFlow
    rw [G.divergence_add f (fun e => g (.inl e) - g (.inr e)) v, ← G.net_label_divergence,
      hf.2 v hvs hvt, hg.balance v hvs hvt, add_zero]

omit [Fintype E] in
/-- The new capacity of a labelled direction accounts for both uses of its own original arc.

Math Workspace anchor: h-0a7d1e85f43bccf7 -/
theorem residual_capacity_applyLayerFlow (cap f : E → ℝ) (g : E ⊕ E → ℝ) (a : E ⊕ E) :
    cost_residual_capacity (fun _ => 0) cap (applyLayerFlow f g) a =
      cost_residual_capacity (fun _ => 0) cap f a - g a + g a.swap := by
  cases a <;> simp [cost_residual_capacity, applyLayerFlow] <;> ring

end MathLibrary.NetworkFlow.Network
