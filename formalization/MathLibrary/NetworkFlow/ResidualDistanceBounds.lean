import MathLibrary.NetworkFlow.ShortestAugmentation
import MathLibrary.NetworkFlow.MaxFlowMinCut

open Quiver

namespace MathLibrary.NetworkFlow

/-- A finite run of exactly the specified number of actual transitions.

Math Workspace anchor: h-c3e3e7fed43f316a -/
inductive TransitionRun {A : Type*} (step : A → A → Prop) : ℕ → A → A → Prop
  | nil (x : A) : TransitionRun step 0 x x
  | cons {x y z : A} {k : ℕ} : step x y → TransitionRun step k y z →
      TransitionRun step (k + 1) x z

/-- Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem TransitionRun.length_le_rank_difference {A : Type*} {step : A → A → Prop}
    (rank : A → ℕ) (progress : ∀ {x y}, step x y → rank x < rank y)
    {k : ℕ} {x y : A} (h : TransitionRun step k x y) : rank x + k ≤ rank y := by
  induction h with
  | nil => simp
  | @cons x y z k hxy _ ih =>
    have h := progress hxy
    omega

/-- A system with a bounded, strictly increasing integer rank admits a terminal run.

Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem exists_terminal_transition_run {A : Type*} (step : A → A → Prop) (rank : A → ℕ)
    (bound : ℕ) (bounded : ∀ x, rank x ≤ bound) (progress : ∀ {x y}, step x y → rank x < rank y)
    (x : A) : ∃ k y, TransitionRun step k x y ∧ ∀ z, ¬ step y z := by
  classical
  suffices ∀ n (u : A), bound - rank u = n →
      ∃ k y, TransitionRun step k u y ∧ ∀ z, ¬ step y z from this _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu
    by_cases next : ∃ y, step u y
    · obtain ⟨y, huy⟩ := next
      have hrank := progress huy
      have hy := bounded y
      have less : bound - rank y < n := by omega
      obtain ⟨k, z, hrun, hstop⟩ := ih _ less y rfl
      exact ⟨k + 1, z, .cons huy hrun, hstop⟩
    · exact ⟨0, u, .nil u, fun z hz => next ⟨z, hz⟩⟩

namespace Network

variable {V E : Type*} (G : Network V E)

private theorem unit_path_weight {A : Type*} [Quiver A] {u v : A} (p : Path u v) :
    p.addWeight (fun {_ _} _ => (1 : ℝ)) = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- In the actual positive labelled residual graph, a walk yields a shortest simple path.

Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem exists_shortest_capacity_path {cap f : E → ℝ} {s t : V}
    (r : G.CapacityResidualPath cap f s t) :
    ∃ p : G.CapacityResidualPath cap f s t, G.IsShortestAugmentingPath p := by
  classical
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  have hn : NoNegativeCycles (V := V) (fun {_ _} _ => (1 : ℝ)) := by
    intro v p _
    rw [unit_path_weight]
    exact_mod_cast Nat.zero_le p.length
  obtain ⟨q, hsimple, _⟩ := exists_simple_path_le_weight hn r
  have h : ∃ n : ℕ, ∃ p : G.CapacityResidualPath cap f s t, p.vertices.Nodup ∧ p.length = n :=
    ⟨q.length, q, hsimple, rfl⟩
  obtain ⟨p, hp, hlen⟩ := Nat.find_spec h
  refine ⟨p, hp, fun q hq => ?_⟩
  rw [hlen]
  exact Nat.find_min' h ⟨q, hq, rfl⟩

/-- Paths of usable residual labels implement exactly the existing residual reachability relation.

Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem residual_reachable_iff_capacity_path {cap f : E → ℝ} {s t : V} :
    G.ResidualReachable cap f s t ↔ Nonempty (G.CapacityResidualPath cap f s t) := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  constructor
  · intro h
    induction h with
    | refl => exact ⟨Path.nil⟩
    | tail _ hstep ih =>
      obtain ⟨p⟩ := ih
      cases hstep with
      | forward e hp => exact ⟨p.cons ⟨.inl e, sub_pos.mpr hp, rfl, rfl⟩⟩
      | backward e hp => exact ⟨p.cons ⟨.inr e, by simpa [cost_residual_capacity] using hp, rfl, rfl⟩⟩
  · rintro ⟨p⟩
    induction p with
    | nil => exact .refl
    | cons _ a ih =>
      obtain ⟨label, ha, rfl, rfl⟩ := a
      cases label with
      | inl e => exact ih.tail (.forward e (sub_pos.mp ha))
      | inr e => exact ih.tail (.backward e (by simpa [cost_residual_capacity] using ha))

/-- An empty labelled residual path space has infinite hop distance.

Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem residual_distance_eq_top_of_no_path {cap f : E → ℝ} {s t : V}
    (h : ¬ Nonempty (G.CapacityResidualPath cap f s t)) :
    G.residual_distance cap f s t = ⊤ := by
  apply top_unique
  apply le_sInf
  rintro _ ⟨p, _⟩
  exact (h ⟨p⟩).elim

/-- Zero distance occurs at equal endpoints.

Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem eq_of_residual_distance_zero {cap f : E → ℝ} {s t : V}
    (hzero : G.residual_distance cap f s t = 0) : s = t := by
  classical
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  have hp : Nonempty (G.CapacityResidualPath cap f s t) := by
    by_contra hn
    have ht := G.residual_distance_eq_top_of_no_path hn
    rw [hzero] at ht
    exact ENat.coe_ne_top 0 ht
  obtain ⟨q⟩ := hp
  obtain ⟨p, hmin⟩ := G.exists_shortest_capacity_path q
  have hlen := G.residual_distance_eq_of_length_minimal p (G.shortest_augmenting_path_le_length hmin)
  have hn : p.length = 0 := by exact_mod_cast hlen.symm.trans hzero
  cases p with
  | nil => rfl
  | cons p a => simp at hn

variable [Fintype V]

/-- Every finite distance is realized by a simple path with at most n minus one arcs.

Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem residual_distance_infty_or_small (cap f : E → ℝ) (s t : V) :
    G.residual_distance cap f s t = ⊤ ∨
      ∃ k < Fintype.card V, G.residual_distance cap f s t = (k : ℕ∞) := by
  classical
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  by_cases h : Nonempty (G.CapacityResidualPath cap f s t)
  · obtain ⟨p⟩ := h
    obtain ⟨q, hq⟩ := G.exists_shortest_capacity_path p
    have card := hq.1.length_le_card
    rw [Path.vertices_length] at card
    exact Or.inr ⟨q.length, by omega,
      G.residual_distance_eq_of_length_minimal q (G.shortest_augmenting_path_le_length hq)⟩
  · exact Or.inl (G.residual_distance_eq_top_of_no_path h)

/-- Natural distance rank gives the unreachable layer rank n. All finite layers are lower.

Math Workspace anchor: h-c3e3e7fed43f316a -/
noncomputable def residualRank (cap f : E → ℝ) (s t : V) : ℕ :=
  (G.residual_distance cap f s t).untopD (Fintype.card V)

/-- Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem residualRank_le_card (cap f : E → ℝ) (s t : V) :
    G.residualRank cap f s t ≤ Fintype.card V := by
  obtain h | ⟨k, hk, hd⟩ := G.residual_distance_infty_or_small cap f s t
  · rw [residualRank, h]
    exact le_rfl
  · simpa [residualRank, hd] using hk.le

/-- Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem residualRank_pos {cap f : E → ℝ} {s t : V} (hst : s ≠ t) :
    0 < G.residualRank cap f s t := by
  obtain h | ⟨k, hk, hd⟩ := G.residual_distance_infty_or_small cap f s t
  · letI : Nonempty V := ⟨s⟩
    simpa [residualRank, h] using (Fintype.card_pos : 0 < Fintype.card V)
  · have hne : k ≠ 0 := by
      intro hz
      subst k
      exact hst (G.eq_of_residual_distance_zero hd)
    simpa [residualRank, hd] using Nat.pos_of_ne_zero hne

/-- Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem residualRank_lt {cap f g : E → ℝ} {s t : V}
    (h : G.residual_distance cap f s t < G.residual_distance cap g s t) :
    G.residualRank cap f s t < G.residualRank cap g s t := by
  obtain hf | ⟨j, hj, hfj⟩ := G.residual_distance_infty_or_small cap f s t
  · exact (not_top_lt (hf ▸ h)).elim
  · obtain hg | ⟨k, _, hgk⟩ := G.residual_distance_infty_or_small cap g s t
    · simpa [residualRank, hfj, hg] using hj
    · have hjk : j < k := by rw [hfj, hgk] at h; exact_mod_cast h
      simpa [residualRank, hfj, hgk] using hjk

/-- Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem residualRank_mono {cap f g : E → ℝ} {s t : V}
    (h : G.residual_distance cap f s t ≤ G.residual_distance cap g s t) :
    G.residualRank cap f s t ≤ G.residualRank cap g s t := by
  rcases lt_or_eq_of_le h with hl | he
  · exact (G.residualRank_lt hl).le
  · unfold residualRank
    rw [he]

variable [Fintype E] [DecidableEq V]

/-- At a feasible flow with no labelled residual path to the sink, the actual reachable cut
certifies maximum flow.

Math Workspace anchor: h-c3e3e7fed43f316a -/
theorem isMaximumFlow_of_no_capacity_path {cap f : E → ℝ} {s t : V}
    (hf : G.FeasibleFlow s t cap f) (h : ¬ Nonempty (G.CapacityResidualPath cap f s t)) :
    G.IsMaximumFlow s t cap f := by
  let S := G.residual_source_set cap f s
  have hs : s ∈ S := G.mem_residual_source_set.mpr .refl
  have ht : t ∉ S := fun hm =>
    h (G.residual_reachable_iff_capacity_path.mp (G.mem_residual_source_set.mp hm))
  have he := (G.flow_value_eq_cut_iff_residual_closed hf hs ht).mpr
    (G.residual_source_set_closed cap f s)
  exact ⟨hf, fun g hg => he.symm ▸ G.flow_value_le_cut_capacity hg hs ht⟩

end Network

end MathLibrary.NetworkFlow
