import MathLibrary.NetworkFlow.LayeredResidual

open Quiver

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

private theorem shortest_capacity_walk_of_walk {cap f : E → ℝ} {s v : V}
    (p : G.CapacityResidualPath cap f s v) :
    letI := G.cost_residual_quiver (fun _ => 0) cap f
    ∃ q : G.CapacityResidualPath cap f s v,
      G.residual_distance cap f s v = q.length ∧ q.length ≤ p.length := by
  classical
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  have hex : ∃ n : ℕ, ∃ q : G.CapacityResidualPath cap f s v, q.length = n :=
    ⟨p.length, p, rfl⟩
  obtain ⟨q, hq⟩ := Nat.find_spec hex
  have hmin (r : G.CapacityResidualPath cap f s v) : q.length ≤ r.length := by
    rw [hq]
    exact Nat.find_min' hex ⟨r, rfl⟩
  exact ⟨q, G.residual_distance_eq_of_length_minimal q hmin, hmin p⟩

private theorem capacity_walk_of_finite_distance {cap f : E → ℝ} {s v : V} {k : ℕ}
    (h : G.residual_distance cap f s v = (k : ℕ∞)) :
    letI := G.cost_residual_quiver (fun _ => 0) cap f
    ∃ p : G.CapacityResidualPath cap f s v, p.length = k := by
  classical
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  have hne : Nonempty (G.CapacityResidualPath cap f s v) := by
    by_contra hnone
    have htop : (⊤ : ℕ∞) ≤ G.residual_distance cap f s v := by
      apply le_sInf
      rintro _ ⟨p, _⟩
      exact (hnone ⟨p⟩).elim
    rw [h] at htop
    exact ENat.coe_ne_top k (top_unique htop)
  obtain ⟨p⟩ := hne
  obtain ⟨q, hq, _⟩ := G.shortest_capacity_walk_of_walk p
  exact ⟨q, by exact_mod_cast hq.symm.trans h⟩

private theorem distance_zero_at_source (cap f : E → ℝ) (s : V) :
    G.residual_distance cap f s s = 0 := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  have hle := G.residual_distance_le_length (Path.nil : G.CapacityResidualPath cap f s s)
  exact le_antisymm (by simpa using hle) bot_le

private theorem old_arrow_finite_distance {cap f : E → ℝ} {s v w : V} {k : ℕ}
    (h : G.residual_distance cap f s v = (k : ℕ∞)) (a : G.CapacityResidualArrow cap f v w) :
    ∃ j ≤ k + 1, G.residual_distance cap f s w = (j : ℕ∞) := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  obtain ⟨p, hp⟩ := G.capacity_walk_of_finite_distance h
  obtain ⟨q, hq, hle⟩ := G.shortest_capacity_walk_of_walk (p.cons a)
  exact ⟨q.length, by simpa [hp] using hle, hq⟩

private theorem swap_tail (a : E ⊕ E) :
    G.cost_residual_network.tail a.swap = G.cost_residual_network.head a := by
  cases a <;> rfl

private theorem swap_head (a : E ⊕ E) :
    G.cost_residual_network.head a.swap = G.cost_residual_network.tail a := by
  cases a <;> rfl

variable [Fintype E] [DecidableEq V]

private theorem old_layers_along_new_path {cap f : E → ℝ} {s t v : V} {L : ℕ} {g : E ⊕ E → ℝ}
    (hg : G.LayerBlockingFlow cap f s t L g)
    (p : G.CapacityResidualPath cap (applyLayerFlow f g) s v) :
    letI := G.cost_residual_quiver (fun _ => 0) cap (applyLayerFlow f g)
    p.length ≤ L → ∃ k ≤ p.length, G.residual_distance cap f s v = (k : ℕ∞) ∧
      (k = p.length → Relation.ReflTransGen (G.LayerSlackStep cap f s L g) s v) := by
  letI := G.cost_residual_quiver (fun _ => 0) cap (applyLayerFlow f g)
  induction p with
  | nil =>
    exact fun _ => ⟨0, le_rfl, G.distance_zero_at_source cap f s, fun _ => .refl⟩
  | @cons u w p a ih =>
    have ht : G.cost_residual_network.tail a.val = u := a.property.2.1
    have hh : G.cost_residual_network.head a.val = w := a.property.2.2
    have hnew : 0 < cost_residual_capacity (fun _ => 0) cap (applyLayerFlow f g) a.val :=
      a.property.1
    rw [residual_capacity_applyLayerFlow] at hnew
    intro hlen
    have hplen : p.length + 1 ≤ L := by simpa using hlen
    obtain ⟨k, hbound, hdist, hslack⟩ := ih (by omega)
    change ∃ j ≤ p.length + 1, G.residual_distance cap f s w = (j : ℕ∞) ∧
      (j = p.length + 1 → Relation.ReflTransGen (G.LayerSlackStep cap f s L g) s w)
    by_cases hrev : 0 < g a.val.swap
    · have hlayer : G.LayeredResidualArc cap f s L a.val.swap := by
        by_contra h
        exact hrev.ne' (hg.support a.val.swap h)
      obtain ⟨_, j, hjw, hju, _⟩ := hlayer
      rw [G.swap_tail, hh] at hjw
      rw [G.swap_head, ht] at hju
      have hkj : k = j + 1 := by exact_mod_cast hdist.symm.trans hju
      exact ⟨j, by omega, hjw, fun heq => by omega⟩
    · have hremaining : g a.val < cost_residual_capacity (fun _ => 0) cap f a.val :=
        by linarith [le_of_not_gt hrev]
      have hold : 0 < cost_residual_capacity (fun _ => 0) cap f a.val :=
        (hg.bounds a.val).1.trans_lt hremaining
      let old : G.CapacityResidualArrow cap f u w := ⟨a.val, hold, ht, hh⟩
      obtain ⟨j, hj, hdj⟩ := G.old_arrow_finite_distance hdist old
      refine ⟨j, by omega, hdj, fun heq => ?_⟩
      have hk : k = p.length := by omega
      have hjk : j = k + 1 := by omega
      have hlayer : G.LayeredResidualArc cap f s L a.val :=
        ⟨hold, k, ht.symm ▸ hdist, hh.symm ▸ (hjk ▸ hdj), by omega⟩
      exact (hslack hk).tail ⟨a.val, hlayer, ht, hh, hremaining⟩

/-- A real blocking phase preserves feasibility and makes the sink distance strictly larger,
including the case of an unreachable sink after the phase.

Math Workspace anchor: h-0a7d1e85f43bccf7 -/
theorem blocking_flow_phase_progress {cap f : E → ℝ} {s t : V} {L : ℕ} {g : E ⊕ E → ℝ}
    (hf : G.FeasibleFlow s t cap f) (hL : G.residual_distance cap f s t = (L : ℕ∞))
    (hg : G.LayerBlockingFlow cap f s t L g) :
    G.FeasibleFlow s t cap (applyLayerFlow f g) ∧
      (L : ℕ∞) < G.residual_distance cap (applyLayerFlow f g) s t := by
  refine ⟨G.applyLayerFlow_feasible hf hg, ?_⟩
  letI := G.cost_residual_quiver (fun _ => 0) cap (applyLayerFlow f g)
  have minLen (p : G.CapacityResidualPath cap (applyLayerFlow f g) s t) : L < p.length := by
    by_contra! hshort
    obtain ⟨k, hk, hdist, hpath⟩ := G.old_layers_along_new_path hg p hshort
    have hkL : k = L := by exact_mod_cast hdist.symm.trans hL
    exact hg.blocked (hpath (le_antisymm hk (by omega)))
  have hd : (((L + 1) : ℕ) : ℕ∞) ≤ G.residual_distance cap (applyLayerFlow f g) s t := by
    apply le_sInf
    rintro _ ⟨p, rfl⟩
    exact_mod_cast Nat.succ_le_of_lt (minLen p)
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self L) hd

end MathLibrary.NetworkFlow.Network
