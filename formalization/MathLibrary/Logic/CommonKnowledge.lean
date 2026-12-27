import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Logic.Function.Iterate

/-!
# Common knowledge

The union of a group's accessibility relations supplies the edges. Exact-length paths
describe finite iteration, and Mathlib's reflexive transitive closure describes common
knowledge. For finite symmetric frames we use Mathlib's simple paths to bound the search.
-/

set_option autoImplicit false

namespace MathLibrary.Logic

open Relation

universe u v

variable {World : Type u} {Agent : Type v}

/-- An accessibility edge is available when some member of the group can use it. -/
def groupAccessibility (accessibility : Agent → World → World → Prop)
    (group : Set Agent) (w v : World) : Prop :=
  ∃ a ∈ group, accessibility a w v

/-- The worlds where the event holds at every successor. -/
def knowledge (r : World → World → Prop) (event : Set World) : Set World :=
  {w | ∀ v, r w v → v ∈ event}

theorem group_knowledge_iff {accessibility : Agent → World → World → Prop}
    {group : Set Agent} {event : Set World} {w : World} :
    w ∈ knowledge (groupAccessibility accessibility group) event ↔
      ∀ a ∈ group, w ∈ knowledge (accessibility a) event := by
  constructor
  · intro h a ha v hv
    exact h v ⟨a, ha, hv⟩
  · intro h v hv
    obtain ⟨a, ha, hav⟩ := hv
    exact h a ha v hav

theorem group_accessibility_reflexive
    {accessibility : Agent → World → World → Prop} {group : Set Agent}
    (nonempty : group.Nonempty) (reflexive : ∀ a ∈ group, Reflexive (accessibility a)) :
    Reflexive (groupAccessibility accessibility group) := by
  obtain ⟨a, ha⟩ := nonempty
  exact fun w => ⟨a, ha, reflexive a ha w⟩

theorem group_accessibility_symmetric
    {accessibility : Agent → World → World → Prop} {group : Set Agent}
    (symmetric : ∀ a ∈ group, Symmetric (accessibility a)) :
    Symmetric (groupAccessibility accessibility group) := by
  intro w v edge
  obtain ⟨a, ha, step⟩ := edge
  exact ⟨a, ha, symmetric a ha step⟩

/-- Length counts edges and may be zero. Worlds can occur more than once. -/
inductive ExactPath (r : World → World → Prop) : ℕ → World → World → Prop
  | nil (w : World) : ExactPath r 0 w w
  | cons {n : ℕ} {w v z : World} :
      r w v → ExactPath r n v z → ExactPath r (n + 1) w z

variable {r : World → World → Prop}

private theorem path_snoc {n : ℕ} {w v z : World}
    (path : ExactPath r n w v) (edge : r v z) : ExactPath r (n + 1) w z := by
  induction path with
  | nil _ => exact .cons edge (.nil _)
  | cons first _ ih => exact .cons first (ih edge)

theorem reachable_iff_exists_exact_path {w v : World} :
    ReflTransGen r w v ↔ ∃ n, ExactPath r n w v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .nil _⟩
    | tail _ edge ih =>
        obtain ⟨n, path⟩ := ih
        exact ⟨n + 1, path_snoc path edge⟩
  · rintro ⟨_, h⟩
    induction h with
    | nil _ => exact .refl
    | cons edge _ ih => exact ReflTransGen.head edge ih

/-- The event holds at every world reachable by a finite path, including the start. -/
def commonKnowledge (r : World → World → Prop) (event : Set World) : Set World :=
  knowledge (ReflTransGen r) event

/-- Math Workspace anchor: h-6c7dd694afb4fece (Paths and finite iteration).
Exactly n iterations check exactly the endpoints of length-n paths. -/
theorem iterate_knowledge_iff_exact (event : Set World) (n : ℕ) (w : World) :
    w ∈ (knowledge r)^[n] event ↔ ∀ v, ExactPath r n w v → v ∈ event := by
  induction n generalizing w with
  | zero =>
      rw [Function.iterate_zero_apply]
      constructor
      · intro hw v path
        cases path
        exact hw
      · intro h
        exact h w (.nil w)
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      constructor
      · intro h v path
        cases path with
        | cons edge suffix => exact (ih _).mp (h _ edge) v suffix
      · intro h v edge
        apply (ih v).mpr
        intro z path
        exact h z (.cons edge path)

/-- Math Workspace anchor: h-6c7dd694afb4fece (Paths and finite iteration).
Every finite iteration holds exactly at the worlds where the event is common knowledge. -/
theorem common_knowledge_iff_iterations (event : Set World) (w : World) :
    w ∈ commonKnowledge r event ↔ ∀ n : ℕ, w ∈ (knowledge r)^[n] event := by
  constructor
  · intro common n
    apply (iterate_knowledge_iff_exact event n w).mpr
    intro v path
    exact common v (reachable_iff_exists_exact_path.mpr ⟨n, path⟩)
  · intro iterates v reach
    obtain ⟨n, path⟩ := reachable_iff_exists_exact_path.mp reach
    exact (iterate_knowledge_iff_exact event n w).mp (iterates n) v path

/-- The event holds here and the candidate holds at every immediate successor. -/
def knowledgeStep (r : World → World → Prop) (event candidate : Set World) : Set World :=
  event ∩ knowledge r candidate

/-- Math Workspace anchor: h-16b63757f4c3a5f0 (Greatest fixed point).
Checking the event here and common knowledge at each successor recovers common knowledge. -/
theorem common_knowledge_fixed (event : Set World) :
    knowledgeStep r event (commonKnowledge r event) = commonKnowledge r event := by
  ext w
  constructor
  · intro h v path
    rcases path.cases_head with rfl | ⟨z, edge, suffix⟩
    · exact h.1
    · exact h.2 z edge v suffix
  · intro common
    exact ⟨common w .refl, fun z edge v suffix =>
      common v (ReflTransGen.head edge suffix)⟩

/-- Math Workspace anchor: h-16b63757f4c3a5f0 (Greatest fixed point).
Any event preserving set closed under the edges lies inside common knowledge. -/
theorem subset_common_knowledge_of_postfixed {event candidate : Set World}
    (h : candidate ⊆ knowledgeStep r event candidate) :
    candidate ⊆ commonKnowledge r event := by
  intro w hw v reach
  have hv : v ∈ candidate := by
    induction reach with
    | refl => exact hw
    | tail _ edge ih => exact (h ih).2 _ edge
  exact (h hv).1

private def looplessGraph (symmetric : Symmetric r) : SimpleGraph World where
  Adj w v := r w v ∧ w ≠ v
  symm _ _ edge := ⟨symmetric edge.1, edge.2.symm⟩
  loopless := ⟨fun _ edge => edge.2 rfl⟩

private theorem exact_path_of_walk {G : SimpleGraph World}
    (liftEdge : ∀ {w v}, G.Adj w v → r w v) {w v : World} (walk : G.Walk w v) :
    ExactPath r walk.length w v := by
  induction walk with
  | nil => exact .nil _
  | cons first _ ih => exact .cons (liftEdge first) ih

/-- Math Workspace anchor: h-7c31f19f68c01901 (Finite distance bound).
Every reachable world in a symmetric finite frame has a route of length at most N - 1. -/
theorem exists_short_path [Fintype World] (symmetric : Symmetric r)
    {N : ℕ} (card_le : Fintype.card World ≤ N) {w v : World} (reach : ReflTransGen r w v) :
    ∃ n ≤ N - 1, ExactPath r n w v := by
  classical
  let G : SimpleGraph World := looplessGraph symmetric
  have graph_reach : ReflTransGen G.Adj w v := by
    induction reach with
    | refl => exact .refl
    | @tail a b _ edge ih =>
        by_cases same : a = b
        · subst b
          exact ih
        · exact .tail ih ⟨edge, same⟩
  obtain ⟨path, is_path, _⟩ := ((G.reachable_iff_reflTransGen w v).mpr graph_reach).exists_path_of_dist
  have shorter := is_path.length_lt
  exact ⟨path.length, by omega, exact_path_of_walk (G := G) (fun edge => edge.1) path⟩

private theorem pad_path (reflexive : Reflexive r) {m n : ℕ} {w v : World}
    (path : ExactPath r m w v) (le : m ≤ n) : ExactPath r n w v := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction extra with
  | zero => exact path
  | succ extra ih => exact path_snoc ih (reflexive v)

/-- Math Workspace anchor: h-7c31f19f68c01901 (Finite distance bound).
Self-loops pad every short path to N - 1, so that single iteration depth is sufficient. -/
theorem common_knowledge_finite_bound [Fintype World] (reflexive : Reflexive r)
    (symmetric : Symmetric r) {N : ℕ} (card_le : Fintype.card World ≤ N)
    (event : Set World) (w : World) :
    w ∈ commonKnowledge r event ↔ w ∈ (knowledge r)^[N - 1] event := by
  constructor
  · intro common
    exact (common_knowledge_iff_iterations event w).mp common _
  · intro iterate v reach
    obtain ⟨n, short, path⟩ := exists_short_path symmetric card_le reach
    exact (iterate_knowledge_iff_exact event _ w).mp iterate v (pad_path reflexive path short)

end MathLibrary.Logic
