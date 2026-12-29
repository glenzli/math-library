import MathLibrary.MathematicalComputerScience.VisibleSaturationTable

/-! The fixed table is exactly endpoint reachability, and yields executable emptiness witnesses. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown
namespace VPA

variable {C R I Q G : Type*}
variable (machine : VPA C R I Q G) (search : SaturationSearch C R I Q G)
variable [Fintype Q] [DecidableEq Q] [Fintype G] [DecidableEq G]

/-- Math Workspace anchor: h-4c027a91b3d40e64 (Reach). -/
def Reach (p q : Q) : Prop :=
  ∃ word : List (Letter C R I), WellMatched word ∧ (p, q) ∈ machine.wordSummary word

omit [Fintype G] in
private theorem seed_mem_saturated {p q : Q} (seed : p = q ∨ ∃ a, q ∈ machine.onInternal p a) :
    (p, q) ∈ machine.saturatedPairs search :=
  machine.round_pairs_mono search (Nat.zero_le _) ((machine.mem_round_zero_iff search p q).mpr seed)

omit [Fintype G] in
private theorem concat_mem_saturated {p s q : Q} (first : (p, s) ∈ machine.saturatedPairs search)
    (second : (s, q) ∈ machine.saturatedPairs search) : (p, q) ∈ machine.saturatedPairs search := by
  rw [← machine.saturated_pairs_fixed search, machine.mem_round_succ_iff]
  exact Or.inr (Or.inl ⟨s, first, second⟩)

omit [Fintype G] in
private theorem wrap_mem_saturated {p q entry exit : Q} {c : C} {r : R} {mark : G}
    (push : (entry, mark) ∈ machine.onCall p c) (inside : (entry, exit) ∈ machine.saturatedPairs search)
    (pop : q ∈ machine.onReturn exit r mark) : (p, q) ∈ machine.saturatedPairs search := by
  rw [← machine.saturated_pairs_fixed search, machine.mem_round_succ_iff]
  exact Or.inr (Or.inr ⟨c, r, entry, exit, mark, push, inside, pop⟩)

private theorem nested_summary_subset_saturated (word : NestedWord C R I) :
    machine.nestedSummary word ⊆ machine.saturatedPairs search := by
  intro pair
  rcases pair with ⟨p, q⟩
  intro represented
  induction word generalizing p q with
  | nil =>
    exact machine.seed_mem_saturated search (Or.inl (Summary.mem_identity.mp represented))
  | internal a rest ih =>
    obtain ⟨s, first, second⟩ := Summary.mem_compose.mp represented
    exact machine.concat_mem_saturated search
      (machine.seed_mem_saturated search (Or.inr ⟨a, machine.mem_internalSummary.mp first⟩)) (ih s q second)
  | wrap c inside r rest innerIH restIH =>
    obtain ⟨s, first, second⟩ := Summary.mem_compose.mp represented
    obtain ⟨entry, exit, mark, push, inner, pop⟩ := machine.mem_wrapSummary.mp first
    exact machine.concat_mem_saturated search (machine.wrap_mem_saturated search push (innerIH entry exit inner) pop)
      (restIH s q second)

/-- Math Workspace anchor: h-4c027a91b3d40e64 (mem_saturated_iff_reach). -/
theorem mem_saturated_iff_reach (p q : Q) :
    (p, q) ∈ machine.saturatedPairs search ↔ machine.Reach p q := by
  constructor
  · intro member
    obtain ⟨recipe, found⟩ := (machine.mem_round_pairs_iff search _ p q).mp member
    have valid := (machine.round_witness_valid search _ found).1
    exact ⟨recipe.word, recipe.word_well_matched, recipe.valid_word_summary machine valid⟩
  · rintro ⟨word, matched, represents⟩
    obtain ⟨nested, rfl⟩ := well_matched_has_nesting matched
    rw [machine.word_summary_eq_nested] at represents
    exact machine.nested_summary_subset_saturated search nested represents

/-- Math Workspace anchor: h-4c027a91b3d40e64 (saturated_has_bounded_witness). -/
theorem saturated_has_bounded_witness {p q : Q} (member : (p, q) ∈ machine.saturatedPairs search) :
    ∃ word : List (Letter C R I), WellMatched word ∧ (p, q) ∈ machine.wordSummary word ∧
      word.length ≤ 3 * 2 ^ (Fintype.card Q ^ 2) - 2 := by
  obtain ⟨recipe, found⟩ := (machine.mem_round_pairs_iff search _ p q).mp member
  obtain ⟨valid, bound⟩ := machine.round_witness_valid search _ found
  exact ⟨recipe.word, recipe.word_well_matched, recipe.valid_word_summary machine valid, bound⟩

/-- Math Workspace anchor: h-4c027a91b3d40e64 (language_nonempty_iff_saturated). -/
theorem language_nonempty_iff_saturated :
    (∃ word : List (Letter C R I), machine.accepts word) ↔
      ∃ p ∈ machine.initial, ∃ q ∈ machine.final, (p, q) ∈ machine.saturatedPairs search := by
  constructor
  · rintro ⟨word, accepted⟩
    obtain ⟨p, initial, q, final, runs⟩ := (machine.accepts_iff_empty_stack_run word).mp accepted
    exact ⟨p, initial, q, final, (machine.mem_saturated_iff_reach search p q).mpr ⟨word, accepted.1, runs⟩⟩
  · rintro ⟨p, initial, q, final, member⟩
    obtain ⟨word, _, runs⟩ := (machine.mem_saturated_iff_reach search p q).mp member
    exact ⟨word, (machine.accepts_iff_empty_stack_run word).mpr ⟨p, initial, q, final, runs⟩⟩

omit [Fintype G] in
/-- Math Workspace anchor: h-4c027a91b3d40e64 (acceptingRecipe). -/
def acceptingRecipe : Option (SaturationRecipe C R I Q G) :=
  (search.states.product search.states).values.findSome? (fun (p, q) =>
    if p ∈ machine.initial ∧ q ∈ machine.final then machine.stabilizedWitnesses search p q
    else none)

omit [Fintype G] in
/-- Math Workspace anchor: h-4c027a91b3d40e64 (acceptanceWitness). -/
def acceptanceWitness : Option (List (Letter C R I)) :=
  (machine.acceptingRecipe search).map SaturationRecipe.word

/-- Math Workspace anchor: h-4c027a91b3d40e64 (acceptance_witness_sound). -/
theorem acceptance_witness_sound {word : List (Letter C R I)}
    (found : machine.acceptanceWitness search = some word) :
    machine.accepts word ∧ word.length ≤ 3 * 2 ^ (Fintype.card Q ^ 2) - 2 := by
  obtain ⟨recipe, selected, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨⟨p, q⟩, _, reads⟩ := chosen_rule_mem selected
  by_cases ending : p ∈ machine.initial ∧ q ∈ machine.final
  · simp only [if_pos ending, machine.stabilized_witnesses_eq] at reads
    obtain ⟨valid, bound⟩ := machine.round_witness_valid search _ reads
    exact ⟨(machine.accepts_iff_empty_stack_run recipe.word).mpr
      ⟨p, ending.1, q, ending.2, recipe.valid_word_summary machine valid⟩, bound⟩
  · simp [ending] at reads

/-- Math Workspace anchor: h-4c027a91b3d40e64 (acceptance_witness_none_iff). -/
theorem acceptance_witness_none_iff :
    machine.acceptanceWitness search = none ↔ ∀ word : List (Letter C R I), ¬ machine.accepts word := by
  constructor
  · intro absent word accepted
    obtain ⟨p, initial, q, final, member⟩ := (machine.language_nonempty_iff_saturated search).mp ⟨word, accepted⟩
    obtain ⟨recipe, found⟩ := (machine.mem_round_pairs_iff search _ p q).mp member
    have noRecipe : machine.acceptingRecipe search = none := Option.map_eq_none_iff.mp absent
    have notChosen := (List.findSome?_eq_none_iff.mp noRecipe) (p, q) ((search.states.product search.states).complete _)
    simp [initial, final, machine.stabilized_witnesses_eq, found] at notChosen
  · intro empty
    cases found : machine.acceptanceWitness search with
    | none => rfl
    | some word => exact (empty word (machine.acceptance_witness_sound search found).1).elim

end VPA
end MathLibrary.MathematicalComputerScience.VisiblyPushdown
