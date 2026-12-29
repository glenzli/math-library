import MathLibrary.MathematicalComputerScience.VisibleRunSummaries
import Mathlib.Data.List.Sublists
import Mathlib.Data.Finset.Card

/-! Synchronous endpoint saturation. Each pair keeps the witness recipe from its first round. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

variable {C R I Q G : Type*}

/-- Math Workspace anchor: h-4c027a91b3d40e64 (Enumeration). -/
structure Enumeration (α : Type*) where
  values : List α
  complete : ∀ a, a ∈ values

namespace Enumeration

variable {α β : Type*}

/-- Math Workspace anchor: h-4c027a91b3d40e64 (product). -/
def product (left : Enumeration α) (right : Enumeration β) : Enumeration (α × β) where
  values := left.values.flatMap fun a => right.values.map (a, ·)
  complete := by
    rintro ⟨a, b⟩
    exact List.mem_flatMap.mpr ⟨a, left.complete a, List.mem_map.mpr ⟨b, right.complete b, rfl⟩⟩

/-- Math Workspace anchor: h-4c027a91b3d40e64 (finsets). -/
def finsets [DecidableEq α] (input : Enumeration α) : Enumeration (Finset α) where
  values := input.values.sublists.map List.toFinset
  complete := by
    intro s
    let chosen := input.values.filter (fun a => decide (a ∈ s))
    refine List.mem_map.mpr ⟨chosen, List.mem_sublists.mpr List.filter_sublist, ?_⟩
    ext a
    simp [chosen, input.complete a]

/-- Math Workspace anchor: h-4c027a91b3d40e64 (ofFintype). -/
noncomputable def ofFintype (α : Type*) [Fintype α] : Enumeration α where
  values := (Finset.univ : Finset α).toList
  complete := fun a => Finset.mem_toList.mpr (Finset.mem_univ a)

end Enumeration

/-- Math Workspace anchor: h-4c027a91b3d40e64 (SaturationSearch). -/
structure SaturationSearch (C R I Q G : Type*) where
  calls : Enumeration C
  returns : Enumeration R
  internals : Enumeration I
  states : Enumeration Q
  marks : Enumeration G
  wrapFirst : Bool := false

/-- Math Workspace anchor: h-4c027a91b3d40e64 (SaturationRule). -/
inductive SaturationRule (C R I Q G : Type*) where
  | empty
  | internal (letter : I)
  | concat (middle : Q)
  | wrap (call : C) (ret : R) (entry exit : Q) (mark : G)

/-- Math Workspace anchor: h-4c027a91b3d40e64 (SaturationRecipe). -/
inductive SaturationRecipe (C R I Q G : Type*) where
  | empty
  | internal (letter : I)
  | concat (middle : Q) (left right : SaturationRecipe C R I Q G)
  | wrap (call : C) (ret : R) (entry exit : Q) (mark : G) (inner : SaturationRecipe C R I Q G)

namespace SaturationRecipe

/-- Math Workspace anchor: h-4c027a91b3d40e64 (word). -/
def word : SaturationRecipe C R I Q G → List (Letter C R I)
  | .empty => []
  | .internal a => [.internal a]
  | .concat _ left right => left.word ++ right.word
  | .wrap c r _ _ _ inner => .call c :: (inner.word ++ [.ret r])

/-- Math Workspace anchor: h-4c027a91b3d40e64 (Valid). -/
def Valid (machine : VPA C R I Q G) : SaturationRecipe C R I Q G → Q → Q → Prop
  | .empty, p, q => p = q
  | .internal a, p, q => q ∈ machine.onInternal p a
  | .concat middle left right, p, q => left.Valid machine p middle ∧ right.Valid machine middle q
  | .wrap c r entry exit mark inner, p, q =>
    (entry, mark) ∈ machine.onCall p c ∧ inner.Valid machine entry exit ∧ q ∈ machine.onReturn exit r mark

end SaturationRecipe

/-- Math Workspace anchor: h-4c027a91b3d40e64 (WitnessTable). -/
abbrev WitnessTable (C R I Q G : Type*) := Q → Q → Option (SaturationRecipe C R I Q G)

namespace SaturationRule

variable (machine : VPA C R I Q G) [DecidableEq Q] [DecidableEq G]

/-- Math Workspace anchor: h-4c027a91b3d40e64 (construct). -/
def construct (previous : WitnessTable C R I Q G) (p q : Q) :
    SaturationRule C R I Q G → Option (SaturationRecipe C R I Q G)
  | .empty => if p = q then some .empty else none
  | .internal a => if q ∈ machine.onInternal p a then some (.internal a) else none
  | .concat middle =>
    (previous p middle).bind (fun left => (previous middle q).map (.concat middle left))
  | .wrap c r entry exit mark =>
    if (entry, mark) ∈ machine.onCall p c ∧ q ∈ machine.onReturn exit r mark then
      (previous entry exit).map (.wrap c r entry exit mark)
    else none

end SaturationRule

namespace SaturationSearch

variable (search : SaturationSearch C R I Q G)

/-- Math Workspace anchor: h-4c027a91b3d40e64 (seedRules). -/
def seedRules : List (SaturationRule C R I Q G) :=
  .empty :: search.internals.values.map SaturationRule.internal

/-- Math Workspace anchor: h-4c027a91b3d40e64 (growRules). -/
def growRules : List (SaturationRule C R I Q G) :=
  let concat := search.states.values.map SaturationRule.concat
  let tuples := search.calls.product
    (search.returns.product (search.states.product (search.states.product search.marks)))
  let wrap := tuples.values.map (fun (c, r, entry, exit, mark) => SaturationRule.wrap c r entry exit mark)
  if search.wrapFirst then wrap ++ concat else concat ++ wrap

/-- Math Workspace anchor: h-4c027a91b3d40e64 (mem_seed_rules). -/
theorem mem_seed_rules (rule : SaturationRule C R I Q G) :
    rule ∈ search.seedRules ↔ rule = .empty ∨ ∃ a, rule = .internal a := by
  simp only [seedRules, List.mem_cons, List.mem_map]
  constructor
  · rintro (same | ⟨a, _, same⟩)
    · exact Or.inl same
    · exact Or.inr ⟨a, same.symm⟩
  · rintro (same | ⟨a, same⟩)
    · exact Or.inl same
    · exact Or.inr ⟨a, search.internals.complete a, same.symm⟩

/-- Math Workspace anchor: h-4c027a91b3d40e64 (mem_grow_rules). -/
theorem mem_grow_rules (rule : SaturationRule C R I Q G) :
    rule ∈ search.growRules ↔
      (∃ s, rule = .concat s) ∨ (∃ c r entry exit mark, rule = .wrap c r entry exit mark) := by
  let tuples := search.calls.product
    (search.returns.product (search.states.product (search.states.product search.marks)))
  have wrap : rule ∈ tuples.values.map (fun (c, r, entry, exit, mark) =>
      SaturationRule.wrap c r entry exit mark) ↔ ∃ c r entry exit mark, rule = .wrap c r entry exit mark := by
    constructor
    · intro member
      obtain ⟨⟨c, r, entry, exit, mark⟩, _, same⟩ := List.mem_map.mp member
      exact ⟨c, r, entry, exit, mark, same.symm⟩
    · rintro ⟨c, r, entry, exit, mark, same⟩
      exact List.mem_map.mpr ⟨(c, r, entry, exit, mark), tuples.complete _, same.symm⟩
  have concat : rule ∈ search.states.values.map SaturationRule.concat ↔ ∃ s, rule = .concat s := by
    constructor
    · intro member
      obtain ⟨s, _, same⟩ := List.mem_map.mp member
      exact ⟨s, same.symm⟩
    · rintro ⟨s, same⟩
      exact List.mem_map.mpr ⟨s, search.states.complete s, same.symm⟩
  change rule ∈ (if search.wrapFirst then
      tuples.values.map (fun (c, r, entry, exit, mark) => SaturationRule.wrap c r entry exit mark) ++
        search.states.values.map SaturationRule.concat
    else search.states.values.map SaturationRule.concat ++
        tuples.values.map (fun (c, r, entry, exit, mark) => SaturationRule.wrap c r entry exit mark)) ↔ _
  split <;> simp only [List.mem_append, wrap, concat, or_comm]

end SaturationSearch

/-- Math Workspace anchor: h-4c027a91b3d40e64 (chosen_rule_mem). -/
theorem chosen_rule_mem {α β : Type*} {rules : List α} {run : α → Option β} {result : β}
    (found : rules.findSome? run = some result) :
    ∃ rule ∈ rules, run rule = some result := by
  obtain ⟨before, rule, after, rfl, reads, _⟩ := List.findSome?_eq_some_iff.mp found
  exact ⟨rule, List.mem_append.mpr (Or.inr (List.mem_cons_self ..)), reads⟩

private theorem find_some_exists {α β : Type*} (rules : List α) (run : α → Option β) :
    (∃ result, rules.findSome? run = some result) ↔ ∃ rule ∈ rules, ∃ result, run rule = some result := by
  simp only [← Option.isSome_iff_exists, List.findSome?_isSome_iff]

namespace VPA

variable (machine : VPA C R I Q G) (search : SaturationSearch C R I Q G)
variable [DecidableEq Q] [DecidableEq G]

/-- Math Workspace anchor: h-4c027a91b3d40e64 (seedWitnesses). -/
def seedWitnesses : WitnessTable C R I Q G := fun p q =>
  search.seedRules.findSome? (SaturationRule.construct machine (fun _ _ => none) p q)

/-- Math Workspace anchor: h-4c027a91b3d40e64 (growWitnesses). -/
def growWitnesses (previous : WitnessTable C R I Q G) : WitnessTable C R I Q G := fun p q =>
  (previous p q).orElse (fun _ => search.growRules.findSome? (SaturationRule.construct machine previous p q))

/-- Math Workspace anchor: h-4c027a91b3d40e64 (saturationRound). -/
def saturationRound : ℕ → WitnessTable C R I Q G
  | 0 => machine.seedWitnesses search
  | n + 1 => machine.growWitnesses search (saturationRound n)

/-- Math Workspace anchor: h-4c027a91b3d40e64 (exists_seed_witness_iff). -/
theorem exists_seed_witness_iff (p q : Q) :
    (∃ recipe, machine.seedWitnesses search p q = some recipe) ↔
      p = q ∨ ∃ a, q ∈ machine.onInternal p a := by
  rw [seedWitnesses, find_some_exists]
  constructor
  · rintro ⟨rule, member, recipe, reads⟩
    rcases (search.mem_seed_rules rule).mp member with rfl | ⟨a, rfl⟩
    · by_cases same : p = q
      · exact Or.inl same
      · simp [SaturationRule.construct, same] at reads
    · have moves : q ∈ machine.onInternal p a := by
        by_contra absent
        simp [SaturationRule.construct, absent] at reads
      exact Or.inr ⟨a, moves⟩
  · rintro (same | ⟨a, moves⟩)
    · exact ⟨.empty, (search.mem_seed_rules _).mpr (Or.inl rfl), .empty, by simp [SaturationRule.construct, same]⟩
    · exact ⟨.internal a, (search.mem_seed_rules _).mpr (Or.inr ⟨a, rfl⟩), .internal a,
        by simp [SaturationRule.construct, moves]⟩

/-- Math Workspace anchor: h-4c027a91b3d40e64 (exists_grow_witness_iff). -/
theorem exists_grow_witness_iff (previous : WitnessTable C R I Q G) (p q : Q) :
    (∃ recipe, machine.growWitnesses search previous p q = some recipe) ↔
      (∃ recipe, previous p q = some recipe) ∨
      (∃ s left right, previous p s = some left ∧ previous s q = some right) ∨
      (∃ c r entry exit mark inner, (entry, mark) ∈ machine.onCall p c ∧
        previous entry exit = some inner ∧ q ∈ machine.onReturn exit r mark) := by
  cases already : previous p q with
  | some recipe => simp [growWitnesses, already]
  | none =>
    simp [growWitnesses, already, find_some_exists]
    constructor
    · rintro ⟨rule, member, recipe, reads⟩
      rcases (search.mem_grow_rules rule).mp member with ⟨s, rfl⟩ | ⟨c, r, entry, exit, mark, rfl⟩
      · change (previous p s).bind (fun left => (previous s q).map (.concat s left)) =
          some recipe at reads
        obtain ⟨left, first, rest⟩ := Option.bind_eq_some_iff.mp reads
        obtain ⟨right, second, _⟩ := Option.map_eq_some_iff.mp rest
        exact Or.inl ⟨s, ⟨left, first⟩, ⟨right, second⟩⟩
      · by_cases moves : (entry, mark) ∈ machine.onCall p c ∧ q ∈ machine.onReturn exit r mark
        · simp only [SaturationRule.construct, if_pos moves, Option.map_eq_some_iff] at reads
          obtain ⟨inner, innerReads, _⟩ := reads
          exact Or.inr ⟨c, r, entry, exit, mark, moves.1, ⟨inner, innerReads⟩, moves.2⟩
        · simp [SaturationRule.construct, moves] at reads
    · rintro (⟨s, ⟨left, first⟩, ⟨right, second⟩⟩ | ⟨c, r, entry, exit, mark, push, ⟨inner, inside⟩, pop⟩)
      · exact ⟨.concat s, (search.mem_grow_rules _).mpr (Or.inl ⟨s, rfl⟩), .concat s left right,
          by simp [SaturationRule.construct, first, second]⟩
      · exact ⟨.wrap c r entry exit mark, (search.mem_grow_rules _).mpr (Or.inr ⟨c, r, entry, exit, mark, rfl⟩),
          .wrap c r entry exit mark inner, by simp [SaturationRule.construct, push, inside, pop]⟩

/-- Math Workspace anchor: h-4c027a91b3d40e64 (grow_preserves_witness). -/
theorem grow_preserves_witness (previous : WitnessTable C R I Q G) {p q : Q}
    {recipe : SaturationRecipe C R I Q G} (recorded : previous p q = some recipe) :
    machine.growWitnesses search previous p q = some recipe := by
  simp [growWitnesses, recorded]

/-- Math Workspace anchor: h-4c027a91b3d40e64 (saturation_witness_persists). -/
theorem saturation_witness_persists {n m : ℕ} {p q : Q} {recipe : SaturationRecipe C R I Q G}
    (earlier : n ≤ m) (recorded : machine.saturationRound search n p q = some recipe) :
    machine.saturationRound search m p q = some recipe := by
  induction earlier with
  | refl => exact recorded
  | step _ ih => exact machine.grow_preserves_witness search _ ih

variable [Fintype Q]

/-- Math Workspace anchor: h-4c027a91b3d40e64 (roundPairs). -/
def roundPairs (n : ℕ) : Summary Q :=
  Finset.univ.filter (fun (p, q) => (machine.saturationRound search n p q).isSome)

/-- Math Workspace anchor: h-4c027a91b3d40e64 (mem_round_pairs_iff). -/
theorem mem_round_pairs_iff (n : ℕ) (p q : Q) :
    (p, q) ∈ machine.roundPairs search n ↔ ∃ recipe, machine.saturationRound search n p q = some recipe := by
  simp [roundPairs, Option.isSome_iff_exists]

/-- Math Workspace anchor: h-4c027a91b3d40e64 (round_pairs_mono). -/
theorem round_pairs_mono {n m : ℕ} (earlier : n ≤ m) :
    machine.roundPairs search n ⊆ machine.roundPairs search m := by
  rintro ⟨p, q⟩ member
  obtain ⟨recipe, reads⟩ := (machine.mem_round_pairs_iff search n p q).mp member
  exact (machine.mem_round_pairs_iff search m p q).mpr
    ⟨recipe, machine.saturation_witness_persists search earlier reads⟩

end VPA

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
