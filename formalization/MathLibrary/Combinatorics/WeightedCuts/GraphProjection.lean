import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Reachability under graph projection with connected fibers -/

set_option autoImplicit false
set_option warningAsError true

open SimpleGraph

namespace MathLibrary.Combinatorics.WeightedCuts

/-- If every fiber is connected in the source graph, each target edge lifts to
a source edge, and each source edge projects to an edge or collapses, then
reachability is preserved and reflected. -/
theorem reachable_iff_of_projection {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : V → W)
    (fiber_reachable : ∀ ⦃x y : V⦄, f x = f y → H.Reachable x y)
    (lift_adj : ∀ ⦃a b : W⦄, G.Adj a b →
      ∃ x y, f x = a ∧ f y = b ∧ H.Adj x y)
    (project_adj : ∀ ⦃x y : V⦄, H.Adj x y → G.Adj (f x) (f y) ∨ f x = f y)
    (u v : V) : H.Reachable u v ↔ G.Reachable (f u) (f v) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons a b _ hab _ ih =>
        rcases project_adj hab with edge | same
        · exact edge.reachable.trans ih
        · rw [same]
          exact ih
  · rintro ⟨p⟩
    have lift_walk {a b : W} (q : G.Walk a b) :
        ∀ {x y : V}, f x = a → f y = b → H.Reachable x y := by
      induction q with
      | nil =>
          intro x y hx hy
          exact fiber_reachable (hx.trans hy.symm)
      | @cons a b _ hab _ ih =>
          intro x y hx hy
          obtain ⟨x', y', hx', hy', hxy⟩ := lift_adj hab
          exact (fiber_reachable (hx.trans hx'.symm)).trans
            (hxy.reachable.trans (ih hy' hy))
    exact lift_walk p rfl rfl

/-- Deleting corresponding edges commutes with the reachability equivalence
when the source edge is the only lift of the target edge and each fiber is
still connected after deletion. -/
theorem reachable_after_delete_edge_iff_of_projection
    {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W} (f : V → W)
    (eH : Sym2 V) (eG : Sym2 W)
    (fiber_reachable : ∀ ⦃x y : V⦄, f x = f y → (H.deleteEdges {eH}).Reachable x y)
    (lift_adj : ∀ ⦃a b : W⦄, G.Adj a b →
      ∃ x y, f x = a ∧ f y = b ∧ H.Adj x y)
    (project_adj : ∀ ⦃x y : V⦄, H.Adj x y → G.Adj (f x) (f y) ∨ f x = f y)
    (match_edge : ∀ ⦃x y : V⦄, H.Adj x y → (s(x, y) = eH ↔ s(f x, f y) = eG))
    (u v : V) :
    (H.deleteEdges {eH}).Reachable u v ↔
      (G.deleteEdges {eG}).Reachable (f u) (f v) := by
  refine reachable_iff_of_projection f fiber_reachable ?_ ?_ u v
  · intro a b hab
    obtain ⟨hab, hne⟩ := SimpleGraph.deleteEdges_adj.mp hab
    obtain ⟨x, y, hx, hy, hxy⟩ := lift_adj hab
    refine ⟨x, y, hx, hy, SimpleGraph.deleteEdges_adj.mpr ⟨hxy, ?_⟩⟩
    intro he
    have h_image := (match_edge hxy).mp (Set.mem_singleton_iff.mp he)
    rw [hx, hy] at h_image
    exact hne (Set.mem_singleton_iff.mpr h_image)
  · intro x y hxy
    obtain ⟨hxy, hne⟩ := SimpleGraph.deleteEdges_adj.mp hxy
    rcases project_adj hxy with edge | same
    · refine Or.inl (SimpleGraph.deleteEdges_adj.mpr ⟨edge, ?_⟩)
      intro he
      have h_preimage := (match_edge hxy).mpr (Set.mem_singleton_iff.mp he)
      exact hne (Set.mem_singleton_iff.mpr h_preimage)
    · exact Or.inr same

end MathLibrary.Combinatorics.WeightedCuts
