import MathLibrary.NetworkFlow.DinitzLayerPush

open Quiver

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

private theorem label_list_length {cap f : E → ℝ} {s t : V} (p : G.CapacityResidualPath cap f s t) :
    letI := G.cost_residual_quiver (fun _ => 0) cap f
    (G.capacityPathLabels p).length = p.length := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  induction p with
  | nil => rfl
  | cons p a ih =>
    change (a.val :: G.capacityPathLabels p).length = (p.cons a).length
    simp [ih]

variable [DecidableEq E]

/-- Updating a current array along the labels adds the same changes as updating from zero. -/
private theorem countedPathUpdate_initial_add (g : E → ℝ) (r : ℝ) (labels : List (E ⊕ E)) :
    (countedPathUpdate g r labels).1 = g + (countedPathUpdate 0 r labels).1 := by
  induction labels with
  | nil =>
    simp [countedPathUpdate]
  | cons label tail ih =>
    funext e
    cases label with
    | inl a =>
      change Function.update (countedPathUpdate g r tail).1 a
        ((countedPathUpdate g r tail).1 a + r) e =
        g e + Function.update (countedPathUpdate 0 r tail).1 a
          ((countedPathUpdate 0 r tail).1 a + r) e
      rw [ih]
      by_cases he : e = a
      · subst e
        simp [add_assoc]
      · simp [Function.update_of_ne he]
    | inr a =>
      change Function.update (countedPathUpdate g r tail).1 a
        ((countedPathUpdate g r tail).1 a - r) e =
        g e + Function.update (countedPathUpdate 0 r tail).1 a
          ((countedPathUpdate 0 r tail).1 a - r) e
      rw [ih]
      by_cases he : e = a
      · subst e
        simp [add_sub_assoc]
      · simp [Function.update_of_ne he]

variable [Fintype E] [DecidableEq V]

private noncomputable def countedLayerMinimum (cap f : E → ℝ) (s : V) (L : ℕ)
    (g : E ⊕ E → ℝ) (labels : List ((E ⊕ E) ⊕ (E ⊕ E))) : Option ℝ × ℕ :=
  let scan := countedBottleneck (G.layerRemaining cap f s L g) 0 labels
  (scan.1, scan.2 + labels.length)

/-- Instrument a successful old-layer push with its real forward-slack minimum
and with direct updates to the current layer flow on the selected labels.

Math Workspace anchor: h-b4a2c4a8506b543f -/
def CountedDinitzLayerPush (cap f : E → ℝ) (s t : V) (L : ℕ)
    (x y : (E ⊕ E → ℝ) × ℕ) : Prop :=
  G.DinitzLayerPush cap f s t L x.1 y.1 ∧
  ∃ (p : G.cost_residual_network.CapacityResidualPath (G.layerRemaining cap f s L x.1) 0 s t)
    (r : ℝ),
    G.cost_residual_network.IsShortestAugmentingPath p ∧
    (G.countedLayerMinimum cap f s L x.1 (G.cost_residual_network.capacityPathLabels p)).1 =
      some r ∧
    (countedPathUpdate x.1 r (G.cost_residual_network.capacityPathLabels p)).1 = y.1 ∧
    y.2 = x.2 +
      (G.countedLayerMinimum cap f s L x.1 (G.cost_residual_network.capacityPathLabels p)).2 +
      (countedPathUpdate x.1 r (G.cost_residual_network.capacityPathLabels p)).2

variable [Fintype V]

private theorem exists_counted_dinitz_layer_step {cap f : E → ℝ} {s t : V} {L : ℕ}
    {g g' : E ⊕ E → ℝ} (h : G.DinitzLayerPush cap f s t L g g') (before : ℕ) :
    ∃ after, G.CountedDinitzLayerPush cap f s t L (g, before) (g', after) ∧
      after ≤ before + 4 * (Fintype.card V - 1) := by
  let H := G.cost_residual_network
  let remaining := G.layerRemaining cap f s L g
  have hcopy := h
  obtain ⟨_, d, heq, hd⟩ := hcopy
  obtain ⟨ops, ⟨_, p, r, hp, hscan, hupdate, _⟩, _⟩ :=
    H.exists_counted_shortest_bottleneck_step hd 0
  let labels := H.capacityPathLabels p
  let scan := G.countedLayerMinimum cap f s L g labels
  let advance := countedPathUpdate g r labels
  have hdirect : advance.1 = g' := by
    change (countedPathUpdate g r labels).1 = g'
    rw [countedPathUpdate_initial_add g r labels, hupdate, heq]
  have hlen : labels.length ≤ Fintype.card V - 1 := by
    letI := H.cost_residual_quiver (fun _ => 0) remaining 0
    have hv := hp.1.length_le_card
    rw [Path.vertices_length] at hv
    have hl : labels.length = p.length := H.label_list_length p
    omega
  have hscanCount : scan.2 ≤ 3 * labels.length := by
    have hb := (countedBottleneck_spec remaining 0 labels).1
    change (countedBottleneck remaining 0 labels).2 + labels.length ≤ _
    omega
  have hupdateCount : advance.2 = labels.length := countedPathUpdate_operations g r labels
  refine ⟨before + scan.2 + advance.2, ⟨h, p, r, hp, hscan, hdirect, rfl⟩, ?_⟩
  omega

private theorem exists_counted_dinitz_layer_run {cap f : E → ℝ} {s t : V} {L : ℕ}
    {g g' : E ⊕ E → ℝ} {k : ℕ}
    (h : TransitionRun (G.DinitzLayerPush cap f s t L) k g g') (before : ℕ) :
    ∃ after, TransitionRun (G.CountedDinitzLayerPush cap f s t L) k (g, before) (g', after) ∧
      after ≤ before + (4 * (Fintype.card V - 1)) * k := by
  induction h generalizing before with
  | nil => exact ⟨before, .nil _, by simp⟩
  | @cons x y z k step _ ih =>
    obtain ⟨next, hnext, hcost⟩ := G.exists_counted_dinitz_layer_step step before
    obtain ⟨after, hrun, hbound⟩ := ih next
    refine ⟨after, .cons hnext hrun, ?_⟩
    rw [Nat.mul_succ]
    omega

/-- In a greedy blocking phase, actual successful paths can be scanned and updated in
at most 4(n-1)m arithmetic operations, including a subtraction per selected layer label for its current slack. Finding those paths is a separate cost.

Math Workspace anchor: h-b4a2c4a8506b543f -/
theorem exists_counted_greedy_blocking_run {cap f : E → ℝ} {s t : V} (hst : s ≠ t)
    (hf : G.FeasibleFlow s t cap f) (L : ℕ) :
    ∃ (k ops : ℕ) (g : E ⊕ E → ℝ), k ≤ Fintype.card E ∧
      TransitionRun (G.CountedDinitzLayerPush cap f s t L) k (0, 0) (g, ops) ∧
      G.LayerBlockingFlow cap f s t L g ∧ ops ≤ (4 * (Fintype.card V - 1)) * Fintype.card E := by
  obtain ⟨k, hk, g, hrun, hblock⟩ := G.exists_greedy_layer_blocking_run hst hf L
  obtain ⟨ops, hcounted, hcost⟩ := G.exists_counted_dinitz_layer_run hrun 0
  exact ⟨k, ops, g, hk, hcounted, hblock,
    (by simpa using hcost : ops ≤ (4 * (Fintype.card V - 1)) * k).trans (Nat.mul_le_mul_left _ hk)⟩

end MathLibrary.NetworkFlow.Network
