import MathLibrary.NetworkFlow.DinitzPhaseCount
import MathLibrary.NetworkFlow.EdmondsKarpPathArithmetic

open Quiver

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- Remaining capacity only in the old forward layer graph.

Math Workspace anchor: h-b4a2c4a8506b543f -/
noncomputable def layerRemaining (cap f : E → ℝ) (s : V) (L : ℕ) (g : E ⊕ E → ℝ) :
    E ⊕ E → ℝ := by
  classical
  exact fun a => if G.LayeredResidualArc cap f s L a then
    cost_residual_capacity (fun _ => 0) cap f a - g a else 0

/-- Positive remaining capacity is exactly an old layer label with slack.

Math Workspace anchor: h-b4a2c4a8506b543f -/
theorem pos_layerRemaining_iff {cap f : E → ℝ} {s : V} {L : ℕ}
    {g : E ⊕ E → ℝ} {a : E ⊕ E} :
    0 < G.layerRemaining cap f s L g a ↔ G.LayeredResidualArc cap f s L a ∧
      g a < cost_residual_capacity (fun _ => 0) cap f a := by
  classical
  by_cases hl : G.LayeredResidualArc cap f s L a <;> simp [layerRemaining, hl, sub_pos]

private theorem layer_walk_shapes {cap f : E → ℝ} {s v : V} {L : ℕ} {g : E ⊕ E → ℝ}
    (p : G.cost_residual_network.CapacityResidualPath (G.layerRemaining cap f s L g) 0 s v) :
    letI := G.cost_residual_network.cost_residual_quiver (fun _ => 0) (G.layerRemaining cap f s L g) 0
    G.residual_distance cap f s v = (p.length : ℕ∞) ∧ p.vertices.Nodup ∧
      ∀ w ∈ p.vertices, ∃ k ≤ p.length, G.residual_distance cap f s w = (k : ℕ∞) := by
  letI := G.cost_residual_network.cost_residual_quiver (fun _ => 0) (G.layerRemaining cap f s L g) 0
  induction p with
  | nil =>
    have hzero : G.residual_distance cap f s s = 0 := by
      letI := G.cost_residual_quiver (fun _ => 0) cap f
      exact G.residual_distance_eq_of_length_minimal
        (Path.nil : G.CapacityResidualPath cap f s s) (fun q => Nat.zero_le q.length)
    refine ⟨hzero, by simp, ?_⟩
    intro x hx
    have hx' : x = s := by simpa using hx
    exact ⟨0, le_rfl, hx' ▸ hzero⟩
  | @cons u w p a ih =>
    obtain ⟨label, hpos, htail, hhead⟩ := a
    cases label with
    | inr b =>
      change 0 < (0 : ℝ) - 0 at hpos
      norm_num at hpos
    | inl b =>
      change 0 < G.layerRemaining cap f s L g b - 0 at hpos
      have hlo := (G.pos_layerRemaining_iff.mp (by simpa using hpos)).1
      obtain ⟨_, k, hu, hv, _⟩ := hlo
      change G.cost_residual_network.tail b = u at htail
      change G.cost_residual_network.head b = w at hhead
      rw [htail] at hu
      rw [hhead] at hv
      have hk : k = p.length := by exact_mod_cast hu.symm.trans ih.1
      have hdist : G.residual_distance cap f s w = ((p.length + 1 : ℕ) : ℕ∞) := hk ▸ hv
      refine ⟨hdist, ?_, ?_⟩
      · rw [Path.vertices_cons, List.concat_eq_append, List.nodup_append]
        refine ⟨ih.2.1, by simp, ?_⟩
        intro x hx y hy hxy
        have hy' : y = w := by simpa using hy
        subst y
        subst x
        obtain ⟨j, hj, hjd⟩ := ih.2.2 w hx
        have heq : j = p.length + 1 := by exact_mod_cast hjd.symm.trans hdist
        omega
      · intro x hx
        rcases (Path.mem_vertices_cons p _).mp hx with old | rfl
        · obtain ⟨j, hj, he⟩ := ih.2.2 x old
          exact ⟨j, hj.trans (Nat.le_succ _), he⟩
        · exact ⟨p.length + 1, le_rfl, hdist⟩

/-- All directed paths in the forward-only remaining layer graph have the old distance as
their length. They are simple, and every route to a fixed endpoint is shortest there.

Math Workspace anchor: h-b4a2c4a8506b543f -/
theorem layer_slack_path_is_shortest {cap f : E → ℝ} {s v : V} {L : ℕ} {g : E ⊕ E → ℝ}
    (p : G.cost_residual_network.CapacityResidualPath (G.layerRemaining cap f s L g) 0 s v) :
    G.cost_residual_network.IsShortestAugmentingPath p := by
  letI := G.cost_residual_network.cost_residual_quiver (fun _ => 0) (G.layerRemaining cap f s L g) 0
  refine ⟨(G.layer_walk_shapes p).2.1, fun q _ => ?_⟩
  have h := (G.layer_walk_shapes p).1.symm.trans (G.layer_walk_shapes q).1
  exact_mod_cast h.le

variable [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A feasible intermediate flow supported on the old layer labels.

Math Workspace anchor: h-b4a2c4a8506b543f -/
def LayerFlowFeasible (cap f : E → ℝ) (s t : V) (L : ℕ) (g : E ⊕ E → ℝ) : Prop :=
  (∀ a, 0 ≤ g a ∧ g a ≤ cost_residual_capacity (fun _ => 0) cap f a) ∧
  (∀ a, ¬ G.LayeredResidualArc cap f s L a → g a = 0) ∧
  ∀ v, v ≠ s → v ≠ t → G.cost_residual_network.divergence g v = 0

/-- A greedy push sends the true minimum forward slack along a layer path.
The inner signed residual representation has zero starting flow, so no reverse is usable.

Math Workspace anchor: h-b4a2c4a8506b543f -/
def DinitzLayerPush (cap f : E → ℝ) (s t : V) (L : ℕ) (g g' : E ⊕ E → ℝ) : Prop :=
  G.LayerFlowFeasible cap f s t L g ∧ ∃ d, g' = g + d ∧
    G.cost_residual_network.ShortestBottleneckStep (G.layerRemaining cap f s L g) s t 0 d

/-- The old layer labels with positive forward slack.

Math Workspace anchor: h-b4a2c4a8506b543f -/
noncomputable def slackLayerLabels (cap f : E → ℝ) (s : V) (L : ℕ) (g : E ⊕ E → ℝ) :
    Finset (E ⊕ E) := by
  classical
  exact Finset.univ.filter fun a => 0 < G.layerRemaining cap f s L g a

omit [DecidableEq V] [DecidableEq E] in
private theorem mem_slackLayerLabels {cap f : E → ℝ} {s : V} {L : ℕ}
    {g : E ⊕ E → ℝ} {a : E ⊕ E} :
    a ∈ G.slackLayerLabels cap f s L g ↔ 0 < G.layerRemaining cap f s L g a := by
  classical
  simp [slackLayerLabels]

omit [DecidableEq V] in
/-- The old layer graph has at most one label per original arc.

Math Workspace anchor: h-b4a2c4a8506b543f -/
theorem slackLayerLabels_card_le (cap f : E → ℝ) (s : V) (L : ℕ) (g : E ⊕ E → ℝ) :
    (G.slackLayerLabels cap f s L g).card ≤ Fintype.card E := by
  classical
  have ends (e : E) (h : G.LayeredResidualArc cap f s L (.inl e))
      (h' : G.LayeredResidualArc cap f s L (.inr e)) : False := by
    obtain ⟨_, j, hj₁, hj₂, _⟩ := h
    obtain ⟨_, k, hk₁, hk₂, _⟩ := h'
    change G.residual_distance cap f s (G.tail e) = (j : ℕ∞) at hj₁
    change G.residual_distance cap f s (G.head e) = ((j + 1 : ℕ) : ℕ∞) at hj₂
    change G.residual_distance cap f s (G.head e) = (k : ℕ∞) at hk₁
    change G.residual_distance cap f s (G.tail e) = ((k + 1 : ℕ) : ℕ∞) at hk₂
    have h₁ : j = k + 1 := by exact_mod_cast hj₁.symm.trans hk₂
    have h₂ : k = j + 1 := by exact_mod_cast hk₁.symm.trans hj₂
    omega
  let index : E ⊕ E → E := Sum.elim id id
  have hinj : Set.InjOn index (G.slackLayerLabels cap f s L g : Set (E ⊕ E)) := by
    intro a ha b hb hab
    have ha' := (G.pos_layerRemaining_iff.mp (G.mem_slackLayerLabels.mp ha)).1
    have hb' := (G.pos_layerRemaining_iff.mp (G.mem_slackLayerLabels.mp hb)).1
    cases a <;> cases b
    · exact congrArg Sum.inl hab
    · change _ = _ at hab
      subst_vars
      exact (ends _ ha' hb').elim
    · change _ = _ at hab
      subst_vars
      exact (ends _ hb' ha').elim
    · exact congrArg Sum.inr hab
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_univ _

omit [DecidableEq E] in
private theorem layerRemaining_nonneg {cap f : E → ℝ} {s t : V} {L : ℕ} {g : E ⊕ E → ℝ}
    (hg : G.LayerFlowFeasible cap f s t L g) (a : E ⊕ E) : 0 ≤ G.layerRemaining cap f s L g a := by
  classical
  by_cases h : G.LayeredResidualArc cap f s L a
  · simpa [layerRemaining, h] using (hg.1 a).2
  · simp [layerRemaining, h]

/-- Math Workspace anchor: h-b4a2c4a8506b543f -/
theorem layerPush_preserves_feasible {cap f : E → ℝ} {s t : V} {L : ℕ} {g g' : E ⊕ E → ℝ}
    (h : G.DinitzLayerPush cap f s t L g g') : G.LayerFlowFeasible cap f s t L g' := by
  classical
  obtain ⟨hg, d, rfl, hd⟩ := h
  have hd' := G.cost_residual_network.shortestBottleneckStep_feasible hd
  refine ⟨?_, ?_, fun v hs ht => ?_⟩
  · intro a
    have hdBound := hd'.1 a
    refine ⟨add_nonneg (hg.1 a).1 hdBound.1, ?_⟩
    by_cases hl : G.LayeredResidualArc cap f s L a
    · rw [layerRemaining, if_pos hl] at hdBound
      change g a + d a ≤ _
      linarith [hdBound.2]
    · rw [layerRemaining, if_neg hl] at hdBound
      exact (show g a + d a ≤ _ by linarith [(hg.1 a).2, hdBound.2])
  · intro a ha
    have hb := hd'.1 a
    rw [layerRemaining, if_neg ha] at hb
    change g a + d a = 0
    rw [hg.2.1 a ha, le_antisymm hb.2 hb.1, add_zero]
  · change G.cost_residual_network.divergence (fun a => g a + d a) v = 0
    rw [G.cost_residual_network.divergence_add g d v, hg.2.2 v hs ht, hd'.2 v hs ht, add_zero]

/-- A literal greedy push eliminates at least one of the old remaining layer labels,
and cannot make any unavailable label available.

Math Workspace anchor: h-b4a2c4a8506b543f -/
theorem layerPush_slack_count_lt {cap f : E → ℝ} {s t : V} {L : ℕ} {g g' : E ⊕ E → ℝ}
    (h : G.DinitzLayerPush cap f s t L g g') :
    (G.slackLayerLabels cap f s L g').card < (G.slackLayerLabels cap f s L g).card := by
  classical
  obtain ⟨_, d, rfl, hstep⟩ := h
  have hd := G.cost_residual_network.shortestBottleneckStep_feasible hstep
  obtain ⟨_, p, r, hp, _, _, ⟨label, ha, hb⟩, hflow⟩ := hstep
  have hpos := G.cost_residual_network.label_positive_capacity p label ha
  have hsat := G.cost_residual_network.residual_capacity_used_after_augmentation hp ha r
  rw [← hflow, hb, sub_self] at hsat
  have hlose : ∃ a ∈ G.slackLayerLabels cap f s L g,
      a ∉ G.slackLayerLabels cap f s L (g + d) := by
    cases label with
    | inr a =>
      change 0 < (0 : ℝ) - 0 at hpos
      simp at hpos
    | inl a =>
      change 0 < G.layerRemaining cap f s L g a - 0 at hpos
      have hpos' : 0 < G.layerRemaining cap f s L g a := by simpa using hpos
      have hl := (G.pos_layerRemaining_iff.mp hpos').1
      change G.layerRemaining cap f s L g a - d a = 0 at hsat
      rw [layerRemaining, if_pos hl] at hsat
      refine ⟨a, G.mem_slackLayerLabels.mpr hpos', fun he => ?_⟩
      have he' := (G.pos_layerRemaining_iff.mp (G.mem_slackLayerLabels.mp he)).2
      change g a + d a < _ at he'
      linarith
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro a ha
    obtain ⟨hl, hs⟩ := G.pos_layerRemaining_iff.mp (G.mem_slackLayerLabels.mp ha)
    change g a + d a < _ at hs
    exact G.mem_slackLayerLabels.mpr
      (G.pos_layerRemaining_iff.mpr ⟨hl, lt_of_le_of_lt (le_add_of_nonneg_right (hd.1 a).1) hs⟩)
  · intro heq
    obtain ⟨a, ha, hn⟩ := hlose
    exact hn (heq.symm ▸ ha)

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem layerWalk_to_capacityPath {cap f : E → ℝ} {s t : V} {L : ℕ} {g : E ⊕ E → ℝ}
    (h : Relation.ReflTransGen (G.LayerSlackStep cap f s L g) s t) :
    Nonempty (G.cost_residual_network.CapacityResidualPath (G.layerRemaining cap f s L g) 0 s t) := by
  apply G.cost_residual_network.residual_reachable_iff_capacity_path.mp
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨a, hl, rfl, rfl, hr⟩ := he
    exact ih.tail (.forward a (by simpa using G.pos_layerRemaining_iff.mpr ⟨hl, hr⟩))

/-- The path pushes from zero layer flow reach a real blocking flow after at most m pushes.

Math Workspace anchor: h-b4a2c4a8506b543f -/
theorem exists_greedy_layer_blocking_run {cap f : E → ℝ} {s t : V} (hst : s ≠ t)
    (hf : G.FeasibleFlow s t cap f) (L : ℕ) :
    ∃ k ≤ Fintype.card E, ∃ g,
      TransitionRun (G.DinitzLayerPush cap f s t L) k 0 g ∧ G.LayerBlockingFlow cap f s t L g := by
  let rank (g : E ⊕ E → ℝ) := Fintype.card E - (G.slackLayerLabels cap f s L g).card
  have prog {g g'} (h : G.DinitzLayerPush cap f s t L g g') : rank g < rank g' := by
    have hlt := G.layerPush_slack_count_lt h
    have hb := G.slackLayerLabels_card_le cap f s L g
    change Fintype.card E - (G.slackLayerLabels cap f s L g).card <
      Fintype.card E - (G.slackLayerLabels cap f s L g').card
    omega
  have hz : G.LayerFlowFeasible cap f s t L 0 := by
    refine ⟨fun a => ⟨le_rfl, ?_⟩, fun _ _ => rfl, fun v _ _ => ?_⟩
    · cases a with
      | inl e => exact sub_nonneg.mpr (hf.1 e).2
      | inr e => simpa [cost_residual_capacity] using (hf.1 e).1
    · simp [divergence, outflow, inflow]
  obtain ⟨k, g, hrun, hstop⟩ := exists_terminal_transition_run (G.DinitzLayerPush cap f s t L) rank
    (Fintype.card E) (fun _ => Nat.sub_le _ _) (fun h => prog h) 0
  have hlen := hrun.length_le_rank_difference rank (fun h => prog h)
  have hk : k ≤ Fintype.card E := by have hh : rank g ≤ Fintype.card E := Nat.sub_le _ _; omega
  have preserve {i u v} (run : TransitionRun (G.DinitzLayerPush cap f s t L) i u v)
      (hu : G.LayerFlowFeasible cap f s t L u) : G.LayerFlowFeasible cap f s t L v := by
    induction run with
    | nil => exact hu
    | cons h _ ih => exact ih (G.layerPush_preserves_feasible h)
  have hg := preserve hrun hz
  refine ⟨k, hk, g, hrun, ⟨hg.1, hg.2.1, hg.2.2, ?_⟩⟩
  intro walk
  obtain ⟨p⟩ := G.layerWalk_to_capacityPath walk
  have initial : G.cost_residual_network.FeasibleFlow s t (G.layerRemaining cap f s L g) 0 := by
    refine ⟨fun a => ⟨le_rfl, G.layerRemaining_nonneg hg a⟩, fun v _ _ => ?_⟩
    simp [divergence, outflow, inflow]
  obtain ⟨d, hd⟩ := G.cost_residual_network.exists_shortestBottleneckStep_of_path hst initial p
  exact hstop (g + d) ⟨hg, d, rfl, hd⟩

end MathLibrary.NetworkFlow.Network
