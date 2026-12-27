import MathLibrary.Logic.KnowledgeIteration
import MathLibrary.Logic.ModalLocality
import Mathlib.Tactic.FinCases

/-!
# Finite knowledge computations

The alternating chains give explicit failures at the first possible depth. A separate
five-world partition model exhibits both the two common-knowledge components and the
four fixed points of the operator for the full event.
-/

set_option autoImplicit false

namespace MathLibrary.Logic

open Relation

namespace ThreeWorldChain

def event : Set (Fin 3) := {x | x ≠ 2}

private theorem zero_not_adjacent_to_two : ¬ alternatingEdges 2 0 2 := by
  rintro ⟨agent, _, edge⟩
  cases agent
  · change (0 : ℕ) / 2 = 2 / 2 at edge
    omega
  · change (0 + 1 : ℕ) / 2 = (2 + 1) / 2 at edge
    omega

private theorem knowledge_step_at_event :
    knowledgeStep (alternatingEdges 2) event event = ({0} : Set (Fin 3)) := by
  ext w
  fin_cases w
  · exact ⟨fun _ => Set.mem_singleton _, fun _ =>
      ⟨by change (0 : Fin 3) ≠ 2; decide,
        fun v edge equal => zero_not_adjacent_to_two (equal ▸ edge)⟩⟩
  · constructor
    · intro h
      have edge : alternatingEdges 2 1 2 := ⟨true, Set.mem_univ _, rfl⟩
      exact (h.2 2 edge rfl).elim
    · intro h
      change (1 : Fin 3) = 0 at h
      omega
  · constructor
    · intro h
      exact (h.1 rfl).elim
    · intro h
      change (2 : Fin 3) = 0 at h
      omega

private theorem knowledge_step_at_origin :
    knowledgeStep (alternatingEdges 2) event ({0} : Set (Fin 3)) = ∅ := by
  ext w
  constructor
  · intro h
    fin_cases w
    · have edge : alternatingEdges 2 0 1 := ⟨false, Set.mem_univ _, rfl⟩
      have impossible : (1 : Fin 3) = 0 := h.2 1 edge
      omega
    · have edge : alternatingEdges 2 1 1 := ⟨false, Set.mem_univ _, rfl⟩
      have impossible : (1 : Fin 3) = 0 := h.2 1 edge
      omega
    · exact h.1 rfl
  · exact False.elim

/-- Math Workspace anchor: h-2584e0c26896f401 (Three-world iteration).
The successive truth sets are the given event, the origin alone, and the empty set. -/
theorem successive_steps :
    (knowledgeStep (alternatingEdges 2) event)^[1] Set.univ = event ∧
    (knowledgeStep (alternatingEdges 2) event)^[2] Set.univ = ({0} : Set (Fin 3)) ∧
    (knowledgeStep (alternatingEdges 2) event)^[3] Set.univ = ∅ := by
  let step := knowledgeStep (alternatingEdges 2) event
  have first : step Set.univ = event := knowledge_step_from_univ event
  have second : step event = {0} := knowledge_step_at_event
  have third : step {0} = ∅ := knowledge_step_at_origin
  refine ⟨by simpa only [Function.iterate_one] using first, ?_, ?_⟩
  · change step (step Set.univ) = _
    rw [first, second]
  · change step (step (step Set.univ)) = _
    rw [first, second, third]

/-- Math Workspace anchor: h-57a4fc628595fd7c (The reachable component).
The false endpoint is two steps from the origin, which satisfies one step of group knowledge.
Math Workspace anchor: h-2584e0c26896f401 (Three-world iteration).
The empty third approximant is the common-knowledge truth set. -/
theorem failure_at_origin :
    ExactPath (alternatingEdges 2) 2 0 2 ∧
    (0 : Fin 3) ∈ knowledge (alternatingEdges 2) event ∧
    commonKnowledge (alternatingEdges 2) event = ∅ := by
  have symmetric : Symmetric (alternatingEdges 2) :=
    group_accessibility_symmetric (fun a _ _ _ h => (alternating_access_equivalence 2 a).symm h)
  have stable := knowledge_step_iterate_eq_common symmetric event (N := 3) (by decide) (by simp)
  exact ⟨(alternating_chain_sharp 2).1, fun _ edge equal => zero_not_adjacent_to_two (equal ▸ edge),
    stable.symm.trans successive_steps.2.2⟩

end ThreeWorldChain

/-- Math Workspace anchor: h-f777f3f5d1386959 (Four-world alternating chain).
The first three depth tests succeed, while the a-b-a path witnesses failure at depth three. -/
theorem four_world_chain_values :
    let event : Set (Fin 4) := {x | x ≠ 3}
    (∀ n ≤ 2, (0 : Fin 4) ∈ (knowledge (alternatingEdges 3))^[n] event) ∧
    (0 : Fin 4) ∉ (knowledge (alternatingEdges 3))^[3] event ∧
    alternatingAccess 3 false 0 1 ∧ alternatingAccess 3 true 1 2 ∧ alternatingAccess 3 false 2 3 := by
  dsimp only
  refine ⟨fun n small => (alternating_chain_sharp 3).2.2.1 n (by omega),
    ?_, rfl, rfl, rfl⟩
  intro h
  exact (iterate_knowledge_iff_exact _ 3 0).mp h 3 (alternating_chain_sharp 3).1 rfl

namespace SplitKnowledge

abbrev Worlds := Fin 5

def partition (agent : Bool) (x : Worlds) : ℕ :=
  if agent then (if 3 ≤ x.val then 3 else x.val) else x.val / 2

def access (a : Bool) (x y : Worlds) : Prop := partition a x = partition a y

abbrev edges := groupAccessibility access Set.univ

def leftBlock : Set Worlds := {x | x.val < 2}

def rightBlock : Set Worlds := leftBlockᶜ

private def representative (x : Worlds) : Worlds := if x.val < 2 then 0 else 3

private theorem edge_side {x y : Worlds} (edge : edges x y) :
    x ∈ leftBlock ↔ y ∈ leftBlock := by
  obtain ⟨agent, _, known⟩ := edge
  change x.val < 2 ↔ y.val < 2
  cases agent
  · change x.val / 2 = y.val / 2 at known
    omega
  · change (if 3 ≤ x.val then 3 else x.val) = (if 3 ≤ y.val then 3 else y.val) at known
    split at known <;> split at known <;> omega

private theorem edges_reflexive : Reflexive edges :=
  fun _ => ⟨false, Set.mem_univ _, rfl⟩

private theorem edges_symmetric : Symmetric edges := by
  rintro _ _ ⟨agent, h, edge⟩
  exact ⟨agent, h, edge.symm⟩

private theorem reaches_representative (x : Worlds) : ReflTransGen edges x (representative x) := by
  fin_cases x
  · exact .refl
  · exact .single ⟨false, Set.mem_univ _, rfl⟩
  · exact .single ⟨false, Set.mem_univ _, rfl⟩
  · exact .refl
  · exact .single ⟨true, Set.mem_univ _, rfl⟩

private theorem reach_iff_same_block {x y : Worlds} :
    ReflTransGen edges x y ↔ (x ∈ leftBlock ↔ y ∈ leftBlock) := by
  constructor
  · intro path
    induction path with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (edge_side edge)
  · intro same
    have reps : representative x = representative y := by
      by_cases left : x ∈ leftBlock
      · exact (if_pos left).trans (if_pos (same.mp left)).symm
      · exact (if_neg left).trans (if_neg (fun hy => left (same.mpr hy))).symm
    have right_reach : ReflTransGen edges y (representative x) := by
      rw [reps]
      exact reaches_representative y
    exact (reaches_representative x).trans (ReflTransGen.symmetric edges_symmetric right_reach)

/-- Math Workspace anchor: h-6d18f294fea2a6df (Common knowledge on two components).
Only the left component satisfies common knowledge; the true agent supplies the failure edge at 4. -/
theorem common_knowledge_and_failure :
    commonKnowledge edges {w | w ≠ 3} = leftBlock ∧ access true 4 3 := by
  refine ⟨?_, rfl⟩
  ext x
  constructor
  · intro common
    by_contra outside
    have target : representative x = 3 := if_neg (show ¬ x.val < 2 from outside)
    have reach : ReflTransGen edges x 3 := by
      simpa only [target] using reaches_representative x
    exact common 3 reach rfl
  · intro inside y reach equal
    subst y
    have impossible := (reach_iff_same_block.mp reach).mp inside
    change (3 : ℕ) < 2 at impossible
    omega

/-- Math Workspace anchor: h-7f201b77d269fc83 (The four fixed points in the split model).
Each fixed set independently includes or omits each component. -/
theorem four_fixed_points (candidate : Set Worlds) :
    knowledgeStep edges Set.univ candidate = candidate ↔
      candidate = ∅ ∨ candidate = leftBlock ∨ candidate = rightBlock ∨ candidate = Set.univ := by
  rw [knowledge_step_univ_fixed_iff_closed edges_reflexive]
  constructor
  · intro closed
    have by_rep (x : Worlds) : x ∈ candidate ↔ representative x ∈ candidate := by
      have reach := reaches_representative x
      exact ⟨fun h => closed x h _ reach,
        fun h => closed _ h x (ReflTransGen.symmetric edges_symmetric reach)⟩
    have shape (x : Worlds) : x ∈ candidate ↔
        (x ∈ leftBlock ∧ (0 : Worlds) ∈ candidate) ∨ (x ∈ rightBlock ∧ (3 : Worlds) ∈ candidate) := by
      rw [by_rep x]
      by_cases hx : x ∈ leftBlock
      · have target : representative x = 0 := if_pos (show x.val < 2 from hx)
        simp [target, rightBlock, hx]
      · have target : representative x = 3 := if_neg (show ¬ x.val < 2 from hx)
        simp [target, rightBlock, hx]
    by_cases include_left : (0 : Worlds) ∈ candidate
    · by_cases include_right : (3 : Worlds) ∈ candidate
      · right; right; right
        ext x
        by_cases hx : x ∈ leftBlock <;> simp [shape x, include_left, include_right, rightBlock, hx]
      · right; left
        ext x
        simp [shape x, include_left, include_right]
    · by_cases include_right : (3 : Worlds) ∈ candidate
      · right; right; left
        ext x
        simp [shape x, include_left, include_right]
      · left
        ext x
        simp [shape x, include_left, include_right]
  · intro choice x hx y path
    have same := reach_iff_same_block.mp path
    rcases choice with rfl | rfl | rfl | rfl
    · exact hx.elim
    · exact same.mp hx
    · exact fun hy => hx (same.mpr hy)
    · exact Set.mem_univ y

end SplitKnowledge

end MathLibrary.Logic
