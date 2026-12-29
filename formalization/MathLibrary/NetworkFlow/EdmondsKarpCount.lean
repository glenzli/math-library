import MathLibrary.NetworkFlow.ShortestBottleneckStep

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Network V E)

private noncomputable def exhaustionFlag (cap f : E → ℝ) (s : V) (a : E ⊕ E) : ℕ := by
  classical
  exact if G.residualRank cap f s (G.cost_residual_network.head a) =
      G.residualRank cap f s (G.cost_residual_network.tail a) + 1 ∧
      ¬ 0 < cost_residual_capacity (fun _ => 0) cap f a then 1 else 0

private noncomputable def labelRank (cap f : E → ℝ) (s : V) (a : E ⊕ E) : ℕ :=
  2 * (G.residualRank cap f s (G.cost_residual_network.tail a) +
       G.residualRank cap f s (G.cost_residual_network.head a)) + G.exhaustionFlag cap f s a

/-- A bounded integer potential on the actual labeled residual network.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
noncomputable def edmondsKarpPotential (cap f : E → ℝ) (s : V) : ℕ :=
  ∑ a : E ⊕ E, G.labelRank cap f s a

omit [DecidableEq V] [DecidableEq E] in
/-- Each of the two labels of an original arc contributes at most four n plus one.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem edmondsKarpPotential_le (cap f : E → ℝ) (s : V) :
    G.edmondsKarpPotential cap f s ≤ (2 * Fintype.card E) * (4 * Fintype.card V + 1) := by
  classical
  have hterm (a : E ⊕ E) : G.labelRank cap f s a ≤ 4 * Fintype.card V + 1 := by
    have hu := G.residualRank_le_card cap f s (G.cost_residual_network.tail a)
    have hv := G.residualRank_le_card cap f s (G.cost_residual_network.head a)
    have hb : G.exhaustionFlag cap f s a ≤ 1 := by unfold exhaustionFlag; split <;> decide
    unfold labelRank
    omega
  calc
    _ ≤ ∑ _ : E ⊕ E, (4 * Fintype.card V + 1) := Finset.sum_le_sum fun a _ => hterm a
    _ = _ := by simp [Fintype.card_sum, two_mul]

omit [Fintype E] [DecidableEq V] in
private theorem labelRank_compares_after_shortest {cap f : E → ℝ} {s t : V}
    {p : G.CapacityResidualPath cap f s t} (hp : G.IsShortestAugmentingPath p)
    {r : ℝ} (hr : 0 < r) (a : E ⊕ E) :
    let f' := G.augmented_flow p r
    G.labelRank cap f s a ≤ G.labelRank cap f' s a ∧
      (a ∈ G.capacityPathLabels p → cost_residual_capacity (fun _ => 0) cap f' a = 0 →
        G.labelRank cap f s a < G.labelRank cap f' s a) := by
  classical
  let f' := G.augmented_flow p r
  let u := G.cost_residual_network.tail a
  let v := G.cost_residual_network.head a
  let d := G.residualRank cap f s
  let d' := G.residualRank cap f' s
  have hu : d u ≤ d' u := G.residualRank_mono (G.residual_distance_le_after_shortest_augmentation hp hr)
  have hv : d v ≤ d' v := G.residualRank_mono (G.residual_distance_le_after_shortest_augmentation hp hr)
  have hflag (x : E → ℝ) : G.exhaustionFlag cap x s a ≤ 1 := by
    unfold exhaustionFlag
    split <;> decide
  by_cases hs : d u + d v = d' u + d' v
  · have hue : d u = d' u := by omega
    have hve : d v = d' v := by omega
    have flag_mono : G.exhaustionFlag cap f s a ≤ G.exhaustionFlag cap f' s a := by
      unfold exhaustionFlag
      by_cases h : d v = d u + 1 ∧ ¬ 0 < cost_residual_capacity (fun _ => 0) cap f a
      · have hdead : ¬ 0 < cost_residual_capacity (fun _ => 0) cap f' a := by
          intro hnew
          have hinc : cost_residual_capacity (fun _ => 0) cap f a <
              cost_residual_capacity (fun _ => 0) cap f' a :=
            (le_of_not_gt h.2).trans_lt hnew
          have hrev := G.reverse_label_used_of_capacity_increase hp hr.le hinc
          have hbad : d u = d v + 1 := by
            have he := G.shortest_path_label_rank_advance hp hrev
            cases a <;> exact he
          omega
        have hnew : d' v = d' u + 1 ∧ ¬ 0 < cost_residual_capacity (fun _ => 0) cap f' a :=
          ⟨by have hh := h.1; omega, hdead⟩
        change (if d v = d u + 1 ∧ ¬ 0 < cost_residual_capacity (fun _ => 0) cap f a then 1 else 0) ≤
          (if d' v = d' u + 1 ∧ ¬ 0 < cost_residual_capacity (fun _ => 0) cap f' a then 1 else 0)
        simp [h, hnew]
      · change (if d v = d u + 1 ∧ ¬ 0 < cost_residual_capacity (fun _ => 0) cap f a then 1 else 0) ≤ _
        rw [if_neg h]
        exact Nat.zero_le _
    refine ⟨?_, fun hused hzero => ?_⟩
    · change 2 * (d u + d v) + G.exhaustionFlag cap f s a ≤
        2 * (d' u + d' v) + G.exhaustionFlag cap f' s a
      omega
    · have hdir : d v = d u + 1 := G.shortest_path_label_rank_advance hp hused
      have hprev : G.exhaustionFlag cap f s a = 0 := by
        have hpos := (G.label_positive_capacity p a hused)
        simp [exhaustionFlag, hpos]
      have hnext : G.exhaustionFlag cap f' s a = 1 := by
        have hd : d' v = d' u + 1 := by omega
        change (if d' v = d' u + 1 ∧ ¬ 0 < cost_residual_capacity (fun _ => 0) cap f' a then 1 else 0) = 1
        have hz : cost_residual_capacity (fun _ => 0) cap f' a = 0 := hzero
        simp [hd, hz]
      change 2 * (d u + d v) + G.exhaustionFlag cap f s a <
        2 * (d' u + d' v) + G.exhaustionFlag cap f' s a
      omega
  · have hstrict : d u + d v < d' u + d' v := by omega
    have hlt : G.labelRank cap f s a < G.labelRank cap f' s a := by
      have hb := hflag f
      change 2 * (d u + d v) + G.exhaustionFlag cap f s a <
        2 * (d' u + d' v) + G.exhaustionFlag cap f' s a
      omega
    exact ⟨hlt.le, fun _ _ => hlt⟩

/-- A real shortest bottleneck augmentation strictly raises the labeled residual potential.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem edmondsKarpPotential_lt_of_step {cap f f' : E → ℝ} {s t : V}
    (h : G.ShortestBottleneckStep cap s t f f') :
    G.edmondsKarpPotential cap f s < G.edmondsKarpPotential cap f' s := by
  obtain ⟨_, p, r, hp, hr, _, ⟨a, ha, heq⟩, rfl⟩ := h
  have hzero : cost_residual_capacity (fun _ => 0) cap (G.augmented_flow p r) a = 0 := by
    rw [G.residual_capacity_used_after_augmentation hp ha, heq, sub_self]
  unfold edmondsKarpPotential
  exact Finset.sum_lt_sum (fun b _ => (G.labelRank_compares_after_shortest hp hr b).1)
    ⟨a, Finset.mem_univ _, (G.labelRank_compares_after_shortest hp hr a).2 ha hzero⟩

/-- The actual finite sequence of shortest bottleneck updates has at most 2m(4n+1) steps.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem edmondsKarp_augmentation_count_le {cap f f' : E → ℝ} {s t : V} {k : ℕ}
    (h : TransitionRun (G.ShortestBottleneckStep cap s t) k f f') :
    k ≤ (2 * Fintype.card E) * (4 * Fintype.card V + 1) := by
  have hcount := h.length_le_rank_difference (fun x => G.edmondsKarpPotential cap x s)
    (fun hstep => G.edmondsKarpPotential_lt_of_step hstep)
  have hb := G.edmondsKarpPotential_le cap f' s
  omega

omit [Fintype V] in
private theorem shortestBottleneckRun_feasible {cap f f' : E → ℝ} {s t : V} {k : ℕ}
    (h : TransitionRun (G.ShortestBottleneckStep cap s t) k f f') (hf : G.FeasibleFlow s t cap f) :
    G.FeasibleFlow s t cap f' := by
  induction h with
  | nil => exact hf
  | cons hstep _ ih => exact ih (G.shortestBottleneckStep_feasible hstep)

/-- Starting from zero, a finite shortest-bottleneck run terminates at a maximum flow.

Math Workspace anchor: h-d99ff5b5320e5ca6 -/
theorem exists_terminating_edmondsKarpRun {s t : V} (hst : s ≠ t) (cap : E → ℝ)
    (hcap : ∀ e, 0 ≤ cap e) :
    ∃ (k : ℕ) (f : E → ℝ), k ≤ (2 * Fintype.card E) * (4 * Fintype.card V + 1) ∧
      TransitionRun (G.ShortestBottleneckStep cap s t) k 0 f ∧
      ¬ Nonempty (G.CapacityResidualPath cap f s t) ∧ G.IsMaximumFlow s t cap f := by
  have hz : G.FeasibleFlow s t cap 0 := by simp [FeasibleFlow, divergence, outflow, inflow, hcap]
  obtain ⟨k, f, hrun, hn⟩ := exists_terminal_transition_run (G.ShortestBottleneckStep cap s t)
    (fun x => G.edmondsKarpPotential cap x s) _ (fun f => G.edmondsKarpPotential_le cap f s)
    (fun h => G.edmondsKarpPotential_lt_of_step h) 0
  have hf := G.shortestBottleneckRun_feasible hrun hz
  have hnpath : ¬ Nonempty (G.CapacityResidualPath cap f s t) := by
    rintro ⟨p⟩
    obtain ⟨next, hn'⟩ := G.exists_shortestBottleneckStep_of_path hst hf p
    exact hn next hn'
  exact ⟨k, f, G.edmondsKarp_augmentation_count_le hrun, hrun, hnpath,
    G.isMaximumFlow_of_no_capacity_path hf hnpath⟩

end MathLibrary.NetworkFlow.Network
