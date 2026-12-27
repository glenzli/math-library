import MathLibrary.Logic.CommonKnowledge

/-!
# Modal locality on epistemic frames

Basic formulas inspect valuations only within their modal radius. The alternating
two-agent chain yields the same local valuations at the start of two finite models
with different common-knowledge outcomes.
-/

set_option autoImplicit false

namespace MathLibrary.Logic

open Relation

universe u v w

/-- The basic language with a complete set of Boolean connectives. -/
inductive BasicFormula (Agent : Type u) (Atom : Type v)
  | falsity
  | truth
  | atom (p : Atom)
  | neg (formula : BasicFormula Agent Atom)
  | conj (left right : BasicFormula Agent Atom)
  | disj (left right : BasicFormula Agent Atom)
  | knows (agent : Agent) (formula : BasicFormula Agent Atom)

namespace BasicFormula

variable {Agent : Type u} {Atom : Type v} {World : Type w}

/-- The depth counts nested knowledge operators. -/
def depth : BasicFormula Agent Atom → ℕ
  | .falsity | .truth | .atom _ => 0
  | .neg formula => formula.depth
  | .conj left right | .disj left right => max left.depth right.depth
  | .knows _ formula => formula.depth + 1

/-- Truth sets on a fixed frame with an atom valuation. -/
def event (access : Agent → World → World → Prop) (value : Atom → Set World) :
    BasicFormula Agent Atom → Set World
  | .falsity => ∅
  | .truth => Set.univ
  | .atom p => value p
  | .neg formula => (event access value formula)ᶜ
  | .conj left right => event access value left ∩ event access value right
  | .disj left right => event access value left ∪ event access value right
  | .knows a formula => knowledge (access a) (event access value formula)

/-- Worlds reached in at most the radius, along any agent's edges. -/
def neighborhood (access : Agent → World → World → Prop) (radius : ℕ)
    (start : World) : Set World :=
  {last | ∃ n ≤ radius, ExactPath (groupAccessibility access Set.univ) n start last}

/-- Math Workspace anchor: h-cdef7b1d3448d24a (Finite-depth locality).
Equal atom valuations inside the radius imply agreement for every formula of that depth. -/
theorem event_iff_of_local_agreement {access : Agent → World → World → Prop}
    {value other : Atom → Set World} (formula : BasicFormula Agent Atom)
    {radius : ℕ} {start : World} (bounded : formula.depth ≤ radius)
    (agree : ∀ z ∈ neighborhood access radius start, ∀ p, z ∈ value p ↔ z ∈ other p) :
    start ∈ event access value formula ↔ start ∈ event access other formula := by
  induction formula generalizing radius start with
  | falsity => rfl
  | truth => rfl
  | atom p => exact agree _ ⟨0, Nat.zero_le _, .nil _⟩ p
  | neg _ ih => exact not_congr (ih bounded agree)
  | conj left right ihl ihr =>
      exact and_congr
        (ihl (le_trans (le_max_left left.depth right.depth) bounded) agree)
        (ihr (le_trans (le_max_right left.depth right.depth) bounded) agree)
  | disj left right ihl ihr =>
      exact or_congr
        (ihl (le_trans (le_max_left left.depth right.depth) bounded) agree)
        (ihr (le_trans (le_max_right left.depth right.depth) bounded) agree)
  | knows agent child ih =>
      change child.depth + 1 ≤ radius at bounded
      have remaining : child.depth ≤ radius - 1 := by omega
      have agreeAt (next : World) (edge : access agent start next) :
          ∀ z ∈ neighborhood access (radius - 1) next,
            ∀ p, z ∈ value p ↔ z ∈ other p := by
        intro z reached p
        obtain ⟨n, hn, path⟩ := reached
        exact agree z ⟨n + 1, by omega, .cons ⟨agent, Set.mem_univ _, edge⟩ path⟩ p
      constructor
      · intro h next edge
        exact (ih remaining (agreeAt next edge)).mp (h next edge)
      · intro h next edge
        exact (ih remaining (agreeAt next edge)).mpr (h next edge)

end BasicFormula

/-- The false agent pairs positions starting at even indices; the true agent
pairs positions starting at odd indices. Equality of pair indices also gives loops. -/
def alternatingAccess (last : ℕ) (agent : Bool) (x y : Fin (last + 1)) : Prop :=
  (x.val + (if agent then 1 else 0)) / 2 = (y.val + (if agent then 1 else 0)) / 2

theorem alternating_access_equivalence (last : ℕ) (agent : Bool) :
    Equivalence (alternatingAccess last agent) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

abbrev alternatingEdges (last : ℕ) : Fin (last + 1) → Fin (last + 1) → Prop :=
  groupAccessibility (alternatingAccess last) Set.univ

abbrev chainStart (last : ℕ) : Fin (last + 1) := ⟨0, Nat.zero_lt_succ _⟩

abbrev chainEnd (last : ℕ) : Fin (last + 1) := ⟨last, Nat.lt_succ_self _⟩

private theorem alternating_edge_distance {last : ℕ} {x y : Fin (last + 1)}
    (edge : alternatingEdges last x y) : x.val ≤ y.val + 1 ∧ y.val ≤ x.val + 1 := by
  obtain ⟨agent, _, h⟩ := edge
  cases agent
  · change x.val / 2 = y.val / 2 at h
    omega
  · change (x.val + 1) / 2 = (y.val + 1) / 2 at h
    omega

private theorem alternating_successor_edge {last : ℕ} (x : Fin (last + 1))
    (room : x.val < last) :
    alternatingEdges last x ⟨x.val + 1, by omega⟩ := by
  by_cases even : x.val % 2 = 0
  · refine ⟨false, Set.mem_univ _, ?_⟩
    change x.val / 2 = (x.val + 1) / 2
    omega
  · refine ⟨true, Set.mem_univ _, ?_⟩
    change (x.val + 1) / 2 = (x.val + 1 + 1) / 2
    omega

private theorem ascending_path {last : ℕ} (n : ℕ) (start : Fin (last + 1))
    (room : start.val + n ≤ last) :
    ExactPath (alternatingEdges last) n start ⟨start.val + n, by omega⟩ := by
  induction n generalizing start with
  | zero => exact .nil start
  | succ n ih =>
      have has_next : start.val < last := by omega
      let next : Fin (last + 1) := ⟨start.val + 1, by omega⟩
      have tail_room : next.val + n ≤ last := by
        dsimp [next]
        omega
      have last_eq : (⟨next.val + n, by omega⟩ : Fin (last + 1)) =
          ⟨start.val + (n + 1), by omega⟩ := by
        apply Fin.ext
        dsimp [next]
        omega
      have path := ExactPath.cons (alternating_successor_edge start has_next) (ih next tail_room)
      rwa [last_eq] at path

private theorem alternating_path_growth {last n : ℕ} {x y : Fin (last + 1)}
    (walk : ExactPath (alternatingEdges last) n x y) : y.val ≤ x.val + n := by
  induction walk with
  | nil _ => exact Nat.le_refl _
  | cons first _ ih =>
      have bound := (alternating_edge_distance first).2
      omega

/-- Math Workspace anchor: h-d37101abd03e40c1 (Sharpness on the alternating chain).
The far endpoint first violates the terminal-complement event at the last depth. -/
theorem alternating_chain_sharp (last : ℕ) :
    ExactPath (alternatingEdges last) last (chainStart last) (chainEnd last) ∧
    (∀ n < last, ¬ ExactPath (alternatingEdges last) n (chainStart last) (chainEnd last)) ∧
    (∀ n < last, chainStart last ∈
      (knowledge (alternatingEdges last))^[n] {z | z ≠ chainEnd last}) ∧
    chainStart last ∉ commonKnowledge (alternatingEdges last) {z | z ≠ chainEnd last} := by
  have path : ExactPath (alternatingEdges last) last (chainStart last) (chainEnd last) := by
    simpa only [chainStart, chainEnd, Nat.zero_add] using
      ascending_path last (chainStart last) (by simp)
  refine ⟨path, ?_, ?_, ?_⟩
  · intro n smaller early
    have h := alternating_path_growth early
    change last ≤ 0 + n at h
    omega
  · intro n smaller
    apply (iterate_knowledge_iff_exact _ _ _).mpr
    intro z early
    change z ≠ chainEnd last
    rintro rfl
    have h := alternating_path_growth early
    change last ≤ 0 + n at h
    omega
  · intro common
    have reach := reachable_iff_exists_exact_path.mpr ⟨last, path⟩
    exact common (chainEnd last) reach rfl

/-- Math Workspace anchor: h-254911f6df61f42f (Two-agent nondefinability).
No basic formula can agree with common knowledge of an atom on all finite S5 frames. -/
theorem common_knowledge_not_basic_definable {Atom : Type u}
    (p : Atom) (formula : BasicFormula Bool Atom) :
    ¬ ∀ (size : ℕ) (access : Bool → Fin size → Fin size → Prop),
      (∀ a, Equivalence (access a)) →
      ∀ (value : Atom → Set (Fin size)) (start : Fin size),
        start ∈ BasicFormula.event access value formula ↔
          start ∈ commonKnowledge (groupAccessibility access Set.univ) (value p) := by
  intro defines
  let last := formula.depth + 1
  let access := alternatingAccess last
  let start := chainStart last
  let finish := chainEnd last
  let first : Atom → Set (Fin (last + 1)) := fun _ => Set.univ
  let second : Atom → Set (Fin (last + 1)) := fun a => {z | a ≠ p ∨ z ≠ finish}
  have s5 : ∀ a, Equivalence (access a) := alternating_access_equivalence last
  have localAgreement : ∀ z ∈ BasicFormula.neighborhood access formula.depth start,
      ∀ a, z ∈ first a ↔ z ∈ second a := by
    intro z reached a
    obtain ⟨n, hn, path⟩ := reached
    have grows := alternating_path_growth path
    have different : z ≠ finish := by
      intro same
      rw [same] at grows
      change formula.depth + 1 ≤ 0 + n at grows
      omega
    exact ⟨fun _ => Or.inr different, fun _ => Set.mem_univ _⟩
  have sameTruth := formula.event_iff_of_local_agreement (Nat.le_refl _) localAgreement
  have all_true : start ∈ commonKnowledge (groupAccessibility access Set.univ) (first p) :=
    fun _ _ => Set.mem_univ _
  have first_true := (defines _ access s5 first start).mpr all_true
  have second_true := (defines _ access s5 second start).mp (sameTruth.mp first_true)
  have reachable := reachable_iff_exists_exact_path.mpr
    ⟨last, (alternating_chain_sharp last).1⟩
  have failed := second_true finish reachable
  exact failed.elim (fun h => h rfl) (fun h => h rfl)

end MathLibrary.Logic
