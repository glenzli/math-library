import MathLibrary.NetworkFlow.FreeArcGeometry

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- An undirected step retains the chosen original arc as a witness.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
def undirectedArcAdj (allowed : Set E) (x y : V) : Prop :=
  ∃ e ∈ allowed, (G.tail e = x ∧ G.head e = y) ∨ (G.tail e = y ∧ G.head e = x)

/-- Reachability in the undirected multigraph of the chosen original arcs.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
abbrev UndirectedArcReachable (allowed : Set E) (x y : V) : Prop :=
  Relation.ReflTransGen (G.undirectedArcAdj allowed) x y

/-- A multigraph is a forest when every arc, viewed as an undirected edge, is a bridge.
Deleting one arc still leaves any other parallel arc available.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
def UndirectedForest (allowed : Set E) : Prop :=
  ∀ e ∈ allowed, ¬ G.UndirectedArcReachable (allowed \ {e}) (G.head e) (G.tail e)

variable [Fintype E] [DecidableEq V]

private theorem divergence_single_direction [DecidableEq E] (e : E) (r : ℝ) (v : V) :
    G.divergence (fun a => if a = e then r else 0) v =
      (if G.tail e = v then r else 0) - (if G.head e = v then r else 0) := by
  have eval (endpoint : E → V) :
      (∑ a, if endpoint a = v then (if a = e then r else 0) else 0) =
        if endpoint e = v then r else 0 := by
    rw [Fintype.sum_eq_single e]
    · simp
    · intro a ha
      simp [ha]
  unfold divergence outflow inflow
  rw [eval, eval]

private theorem exists_arc_step_direction {allowed : Set E} {x y : V}
    (h : G.undirectedArcAdj allowed x y) :
    ∃ d : E → ℝ, (∀ e ∉ allowed, d e = 0) ∧
      ∀ v, G.divergence d v = (if x = v then 1 else 0) - (if y = v then 1 else 0) := by
  classical
  obtain ⟨e, he, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩ := h
  · refine ⟨fun a => if a = e then 1 else 0, fun a ha => if_neg ?_, fun v => ?_⟩
    · rintro rfl
      exact ha he
    · rw [G.divergence_single_direction, ht, hh]
  · refine ⟨fun a => if a = e then -1 else 0, fun a ha => if_neg ?_, fun v => ?_⟩
    · rintro rfl
      exact ha he
    · rw [G.divergence_single_direction, ht, hh]
      by_cases h₁ : x = v <;> by_cases h₂ : y = v <;> simp [h₁, h₂]

/-- Undirected reachability transports a unit with a signed direction supported on the actual arcs.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
theorem exists_undirected_transport_direction {allowed : Set E} {x y : V}
    (h : G.UndirectedArcReachable allowed x y) :
    ∃ d : E → ℝ, (∀ e ∉ allowed, d e = 0) ∧
      ∀ v, G.divergence d v = (if x = v then 1 else 0) - (if y = v then 1 else 0) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ _ => rfl, by simp [divergence, outflow, inflow]⟩
  | tail _ hit ih =>
    obtain ⟨d, dh, hd⟩ := ih
    obtain ⟨q, qh, hq⟩ := G.exists_arc_step_direction hit
    refine ⟨d + q, fun e he => ?_, fun v => ?_⟩
    · change d e + q e = 0
      simp [dh e he, qh e he]
    · change G.divergence (fun e => d e + q e) v = _
      rw [G.divergence_add d q v, hd, hq]
      ring

/-- An alternate undirected route around an allowed arc generates a nonzero circulation.
The direction has value one on the deleted arc.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
theorem exists_balanced_direction_of_detour {allowed : Set E} {e : E} (he : e ∈ allowed)
    (hroute : G.UndirectedArcReachable (allowed \ {e}) (G.head e) (G.tail e)) :
    ∃ d : E → ℝ, G.BalancedDirection allowed d ∧ d e = 1 := by
  classical
  obtain ⟨q, hq_support, hq⟩ := G.exists_undirected_transport_direction hroute
  let a : E → ℝ := fun x => if x = e then 1 else 0
  have hq_zero : q e = 0 := hq_support e (by simp)
  refine ⟨a + q, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    have hne : x ≠ e := fun h => hx (h.symm ▸ he)
    change a x + q x = 0
    simp [a, hne, hq_support x (fun h => hx h.1)]
  · intro v
    change G.divergence (fun x => a x + q x) v = _
    rw [G.divergence_add a q v, G.divergence_single_direction, hq]
    ring
  · change a e + q e = 1
    simp [a, hq_zero]

/-- A circulation supported on a forest vanishes, as seen by cutting at each bridge.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
theorem balanced_direction_eq_zero_of_forest [Fintype V] {allowed : Set E} {d : E → ℝ}
    (hforest : G.UndirectedForest allowed) (hd : G.BalancedDirection allowed d) : d = 0 := by
  classical
  funext e
  by_cases he : e ∈ allowed
  · let cut : Finset V := Finset.univ.filter
      (G.UndirectedArcReachable (allowed \ {e}) (G.head e))
    have mem_cut (v : V) :
        v ∈ cut ↔ G.UndirectedArcReachable (allowed \ {e}) (G.head e) v := by simp [cut]
    have hin : G.head e ∈ cut := (mem_cut _).2 Relation.ReflTransGen.refl
    have hout : G.tail e ∉ cut := fun h => hforest e he ((mem_cut _).1 h)
    have hclosed (a : E) (ha : a ∈ allowed) (hne : a ≠ e) :
        G.tail a ∈ cut ↔ G.head a ∈ cut := by
      have hay : a ∈ allowed \ {e} := ⟨ha, by simpa using hne⟩
      rw [mem_cut, mem_cut]
      exact ⟨fun h => h.tail ⟨a, hay, Or.inl ⟨rfl, rfl⟩⟩,
        fun h => h.tail ⟨a, hay, Or.inr ⟨rfl, rfl⟩⟩⟩
    have hleave : ∑ a ∈ G.leaving cut, d a = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hm : G.tail a ∈ cut ∧ G.head a ∉ cut := by simpa [leaving] using ha
      apply hd.1 a
      intro has
      by_cases hae : a = e
      · exact hout (hae ▸ hm.1)
      · exact hm.2 ((hclosed a has hae).1 hm.1)
    have heIn : e ∈ G.entering cut := by simpa [entering] using And.intro hout hin
    have henter : ∑ a ∈ G.entering cut, d a = d e := by
      refine Finset.sum_eq_single e (fun a ha hne => ?_) (fun h => (h heIn).elim)
      have hm : G.tail a ∉ cut ∧ G.head a ∈ cut := by simpa [entering] using ha
      exact hd.1 a (fun has => hm.1 ((hclosed a has hne).2 hm.2))
    have hcut := G.sum_divergence_eq_cut d cut
    rw [hleave, henter] at hcut
    simp [hd.2] at hcut
    exact hcut
  · exact hd.1 e he

/-- The supported divergence kernel is trivial exactly for an undirected forest.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
theorem undirectedForest_iff_balanced_directions_zero [Fintype V] (allowed : Set E) :
    G.UndirectedForest allowed ↔ ∀ d, G.BalancedDirection allowed d → d = 0 := by
  refine ⟨fun h _ hd => G.balanced_direction_eq_zero_of_forest h hd, ?_⟩
  intro h e he hroute
  obtain ⟨d, hd, hone⟩ := G.exists_balanced_direction_of_detour he hroute
  rw [h d hd] at hone
  exact zero_ne_one hone

/-- Free-arc forest criterion for the actual bounded flow polytope.

Math Workspace anchor: h-7e755eb0ce8ba5bc -/
theorem extreme_iff_free_arcs_forest [Fintype V] {lower upper : E → ℝ} {supply : V → ℝ}
    {f : E → ℝ} (hf : f ∈ G.flowPolytope lower upper supply) :
    f ∈ (G.flowPolytope lower upper supply).extremePoints ℝ ↔
      G.UndirectedForest (freeArcs lower upper f) :=
  (G.extreme_iff_free_directions_zero hf).trans
    (G.undirectedForest_iff_balanced_directions_zero (freeArcs lower upper f)).symm

end MathLibrary.NetworkFlow.Network
