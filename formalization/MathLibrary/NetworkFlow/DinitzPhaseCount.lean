import MathLibrary.NetworkFlow.ResidualDistanceBounds
import MathLibrary.NetworkFlow.BlockingFlowProgress

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : Network V E)

/-- A successful phase chooses a real blocking flow on the current old residual levels.

Math Workspace anchor: h-c3e3e7fed43f316a -/
def DinitzPhase (cap : E → ℝ) (s t : V) (f f' : E → ℝ) : Prop :=
  G.FeasibleFlow s t cap f ∧ ∃ (L : ℕ) (g : E ⊕ E → ℝ),
    G.residual_distance cap f s t = (L : ℕ∞) ∧ G.LayerBlockingFlow cap f s t L g ∧
    f' = applyLayerFlow f g

/-- Every residual layer graph has a blocking flow, given by a maximum of its forward-only flow
problem. This establishes existence of an outer phase.

Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem exists_layerBlockingFlow {cap f : E → ℝ} {s t : V} (hst : s ≠ t)
    (hf : G.FeasibleFlow s t cap f) (L : ℕ) :
    ∃ g : E ⊕ E → ℝ, G.LayerBlockingFlow cap f s t L g := by
  classical
  let layerCap (a : E ⊕ E) :=
    if G.LayeredResidualArc cap f s L a then cost_residual_capacity (fun _ => 0) cap f a else 0
  have hcap (a : E ⊕ E) : 0 ≤ cost_residual_capacity (fun _ => 0) cap f a := by
    cases a with
    | inl e => exact sub_nonneg.mpr (hf.1 e).2
    | inr e => exact sub_nonneg.mpr (by simpa using (hf.1 e).1)
  have tle (a : E ⊕ E) : layerCap a ≤ cost_residual_capacity (fun _ => 0) cap f a := by
    by_cases h : G.LayeredResidualArc cap f s L a <;> simp [layerCap, h, hcap]
  have layerNonneg (a : E ⊕ E) : 0 ≤ layerCap a := by
    by_cases h : G.LayeredResidualArc cap f s L a <;> simp [layerCap, h, hcap]
  let H := G.cost_residual_network
  obtain ⟨g, _, hmax, _⟩ := H.max_flow_min_cut_real hst layerCap layerNonneg
  refine ⟨g, ⟨fun a => ⟨(hmax.1.1 a).1, ((hmax.1.1 a).2).trans (tle a)⟩, ?_, hmax.1.2, ?_⟩⟩
  · intro a ha
    exact le_antisymm (by simpa [layerCap, ha] using (hmax.1.1 a).2) (hmax.1.1 a).1
  · have reachable {v : V} (hwalk : Relation.ReflTransGen (G.LayerSlackStep cap f s L g) s v) :
        H.ResidualReachable layerCap g s v := by
      induction hwalk with
      | refl => exact .refl
      | tail _ hstep ih =>
        obtain ⟨a, hl, rfl, rfl, ha⟩ := hstep
        exact ih.tail (.forward a (by simpa [layerCap, hl] using ha))
    exact fun hwalk => H.sink_not_residual_reachable_of_maximum hst hmax (reachable hwalk)

/-- A feasible flow with a source-to-sink residual path admits another actual Dinitz phase.

Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem exists_dinitzPhase_of_path {cap f : E → ℝ} {s t : V} (hst : s ≠ t)
    (hf : G.FeasibleFlow s t cap f) (p : G.CapacityResidualPath cap f s t) :
    ∃ f', G.DinitzPhase cap s t f f' := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  obtain ⟨q, hq⟩ := G.exists_shortest_capacity_path p
  have hL := G.residual_distance_eq_of_length_minimal q (G.shortest_augmenting_path_le_length hq)
  obtain ⟨g, hg⟩ := G.exists_layerBlockingFlow hst hf q.length
  exact ⟨applyLayerFlow f g, hf, q.length, g, hL, hg, rfl⟩

/-- On the relation of actual successful phases, the natural residual sink rank strictly grows.

Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem dinitzPhase_rank_lt {cap f f' : E → ℝ} {s t : V}
    (h : G.DinitzPhase cap s t f f') :
    G.residualRank cap f s t < G.residualRank cap f' s t := by
  obtain ⟨hf, L, g, hL, hg, rfl⟩ := h
  apply G.residualRank_lt
  rw [hL]
  exact (G.blocking_flow_phase_progress hf hL hg).2

omit [Fintype V] in
private theorem dinitzRun_feasible {cap f f' : E → ℝ} {s t : V} {k : ℕ}
    (h : TransitionRun (G.DinitzPhase cap s t) k f f') (hf : G.FeasibleFlow s t cap f) :
    G.FeasibleFlow s t cap f' := by
  induction h with
  | nil => exact hf
  | cons hphase _ ih =>
    obtain ⟨hflow, _, _, _, hg, rfl⟩ := hphase
    exact ih (G.applyLayerFlow_feasible hflow hg)

/-- Every run of successful Dinitz phases on the actual graph has at most n minus one phases.

Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem dinitz_successful_phases_le {cap f f' : E → ℝ} {s t : V} (hst : s ≠ t)
    {k : ℕ} (h : TransitionRun (G.DinitzPhase cap s t) k f f') :
    k ≤ Fintype.card V - 1 := by
  have hpos := G.residualRank_pos (cap := cap) (f := f) hst
  have hcard := G.residualRank_le_card cap f' s t
  have hrun := h.length_le_rank_difference (fun x => G.residualRank cap x s t)
    (fun hstep => G.dinitzPhase_rank_lt hstep)
  omega

/-- A Dinitz run from the zero flow has a terminal feasible maximum flow and meets the phase bound.

Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem exists_terminating_dinitzRun {s t : V} (hst : s ≠ t) (cap : E → ℝ) (hcap : ∀ e, 0 ≤ cap e) :
    ∃ (k : ℕ) (f : E → ℝ), k ≤ Fintype.card V - 1 ∧
      TransitionRun (G.DinitzPhase cap s t) k 0 f ∧
      ¬ Nonempty (G.CapacityResidualPath cap f s t) ∧ G.IsMaximumFlow s t cap f := by
  have hzero : G.FeasibleFlow s t cap 0 := by simp [FeasibleFlow, divergence, outflow, inflow, hcap]
  obtain ⟨k, f, hrun, hn⟩ := exists_terminal_transition_run (G.DinitzPhase cap s t)
    (fun x => G.residualRank cap x s t) (Fintype.card V)
    (fun x => G.residualRank_le_card cap x s t) (fun h => G.dinitzPhase_rank_lt h) 0
  have hf := G.dinitzRun_feasible hrun hzero
  have hnpath : ¬ Nonempty (G.CapacityResidualPath cap f s t) := by
    rintro ⟨p⟩
    obtain ⟨next, hn'⟩ := G.exists_dinitzPhase_of_path hst hf p
    exact hn next hn'
  exact ⟨k, f, G.dinitz_successful_phases_le hst hrun, hrun, hnpath,
    G.isMaximumFlow_of_no_capacity_path hf hnpath⟩

end MathLibrary.NetworkFlow.Network
