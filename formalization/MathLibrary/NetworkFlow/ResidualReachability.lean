import MathLibrary.NetworkFlow.FiniteNetwork
import Mathlib.Logic.Relation

/-! # Edge-labelled residual reachability and cut closure -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow

/-- A simple path records the earlier vertices in reverse order. Every new step ends at a vertex
absent from the entire preceding path. -/
inductive SimpleRelationPath {V : Type*} (r : V → V → Prop) (s : V) : V → List V → Prop
  | start : SimpleRelationPath r s s []
  | extend {v w : V} {previous : List V} :
      SimpleRelationPath r s v previous → r v w → w ∉ v :: previous →
        SimpleRelationPath r s w (v :: previous)

private theorem SimpleRelationPath.prefix_at {V : Type*} {r : V → V → Prop}
    {s t : V} {previous : List V} (path : SimpleRelationPath r s t previous) :
    ∀ v ∈ t :: previous, ∃ earlier, SimpleRelationPath r s v earlier := by
  induction path with
  | start =>
      intro v hv
      have eq : v = s := by simpa using hv
      subst v
      exact ⟨[], .start⟩
  | @extend v w earlier path edge fresh ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨_, .extend path edge fresh⟩
      · exact ih u hu

/-- Reachability by a finite directed walk gives reachability by a path without repeated vertices.
An extension that revisits a vertex can be replaced by the prefix ending at that vertex.

Math Workspace anchor: h-31d508f4384ead64 -/
theorem refl_trans_gen_iff_simple_path {V : Type*} {r : V → V → Prop} {s t : V} :
    Relation.ReflTransGen r s t ↔ ∃ earlier, SimpleRelationPath r s t earlier := by
  classical
  constructor
  · intro walk
    induction walk with
    | refl => exact ⟨[], .start⟩
    | @tail v w _ step ih =>
        obtain ⟨earlier, path⟩ := ih
        by_cases revisit : w ∈ v :: earlier
        · exact path.prefix_at w revisit
        · exact ⟨_, .extend path step revisit⟩
  · rintro ⟨_, path⟩
    induction path with
    | start => exact .refl
    | extend _ step _ ih => exact ih.tail step

namespace Network

variable {V E : Type*} (G : Network V E)

/-- Each residual step identifies an original arc and the sign of its update.

Math Workspace anchor: h-31d508f4384ead64 -/
inductive ResidualStep (cap f : E → ℝ) : V → V → Prop
  | forward (e : E) (positive : f e < cap e) : ResidualStep cap f (G.tail e) (G.head e)
  | backward (e : E) (positive : 0 < f e) : ResidualStep cap f (G.head e) (G.tail e)

/-- Residual reachability includes the empty path at its starting vertex. -/
abbrev ResidualReachable (cap f : E → ℝ) : V → V → Prop :=
  Relation.ReflTransGen (G.ResidualStep cap f)

/-- Vertex sets with no outgoing residual step. -/
def ResidualClosed (cap f : E → ℝ) (S : Finset V) : Prop :=
  ∀ ⦃v w⦄, v ∈ S → G.ResidualStep cap f v w → w ∈ S

theorem residual_reachable_mem_of_closed {cap f : E → ℝ} {s v : V} {S : Finset V}
    (closed : G.ResidualClosed cap f S) (hs : s ∈ S)
    (walk : G.ResidualReachable cap f s v) : v ∈ S := by
  induction walk with
  | refl => exact hs
  | tail _ step ih => exact closed ih step

section ReachableSets

variable [Fintype V]

/-- All vertices reachable from the source via residual steps.

Math Workspace anchor: h-31d508f4384ead64 -/
noncomputable def residual_source_set (cap f : E → ℝ) (s : V) : Finset V := by
  classical
  exact Finset.univ.filter (G.ResidualReachable cap f s)

theorem mem_residual_source_set {cap f : E → ℝ} {s v : V} :
    v ∈ G.residual_source_set cap f s ↔ G.ResidualReachable cap f s v := by
  classical
  simp [residual_source_set]

theorem residual_source_set_closed (cap f : E → ℝ) (s : V) :
    G.ResidualClosed cap f (G.residual_source_set cap f s) := by
  intro v w reached step
  exact G.mem_residual_source_set.mpr ((G.mem_residual_source_set.mp reached).tail step)

end ReachableSets

section Cuts

variable [Fintype E] [DecidableEq V]

/-- Residual closure is equivalent to fullness of outgoing arcs and emptiness of incoming arcs. -/
theorem residual_closed_iff_saturated {s t : V} {cap f : E → ℝ}
    (hf : G.FeasibleFlow s t cap f) (S : Finset V) :
    G.ResidualClosed cap f S ↔
      (∀ e ∈ G.leaving S, f e = cap e) ∧ (∀ e ∈ G.entering S, f e = 0) := by
  constructor
  · intro closed
    constructor
    · intro e he
      obtain ⟨inside, outside⟩ := (Finset.mem_filter.mp he).2
      exact le_antisymm (hf.1 e).2 (le_of_not_gt fun h => outside (closed inside (.forward e h)))
    · intro e he
      obtain ⟨outside, inside⟩ := (Finset.mem_filter.mp he).2
      exact le_antisymm (le_of_not_gt fun h => outside (closed inside (.backward e h))) (hf.1 e).1
  · rintro ⟨hout, hin⟩ v w inside step
    cases step with
    | forward e positive =>
        by_contra outside
        have he : e ∈ G.leaving S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, inside, outside⟩
        exact (ne_of_lt positive) (hout e he)
    | backward e positive =>
        by_contra outside
        have he : e ∈ G.entering S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, outside, inside⟩
        exact (ne_of_gt positive) (hin e he)

/-- A cut has capacity equal to a feasible flow value exactly when no residual step leaves it.

Math Workspace anchor: h-31d508f4384ead64 -/
theorem flow_value_eq_cut_iff_residual_closed {s t : V} {cap f : E → ℝ}
    (hf : G.FeasibleFlow s t cap f) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    G.flow_value s f = G.cut_capacity cap S ↔ G.ResidualClosed cap f S :=
  (G.flow_value_eq_cut_capacity_iff hf hs ht).trans (G.residual_closed_iff_saturated hf S).symm

end Cuts

end Network

end MathLibrary.NetworkFlow
