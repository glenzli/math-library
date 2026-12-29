import MathLibrary.MathematicalComputerScience.VisibleSaturationRounds

/-! Correctness and a word-length bound for the recorded saturation witnesses. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

variable {C R I Q G : Type*}

namespace SaturationRecipe

private def nesting : SaturationRecipe C R I Q G → NestedWord C R I
  | .empty => .nil
  | .internal a => .internal a .nil
  | .concat _ left right => left.nesting.append right.nesting
  | .wrap c r _ _ _ inside => .wrap c inside.nesting r .nil

private theorem nesting_word (recipe : SaturationRecipe C R I Q G) :
    recipe.nesting.word = recipe.word := by
  induction recipe <;> simp [nesting, word, NestedWord.word, NestedWord.word_append, *]

/-- Math Workspace anchor: h-4c027a91b3d40e64 (word_well_matched). -/
theorem word_well_matched (recipe : SaturationRecipe C R I Q G) : WellMatched recipe.word :=
  recipe.nesting_word ▸ nested_word_well_matched recipe.nesting

variable (machine : VPA C R I Q G) [Fintype Q] [DecidableEq Q] [Fintype G] [DecidableEq G]

/-- Math Workspace anchor: h-4c027a91b3d40e64 (valid_word_summary). -/
theorem valid_word_summary (recipe : SaturationRecipe C R I Q G) {p q : Q}
    (valid : recipe.Valid machine p q) : (p, q) ∈ machine.wordSummary recipe.word := by
  induction recipe generalizing p q with
  | empty => exact (machine.word_summary_nil p q).mpr valid
  | internal a => exact (machine.word_summary_internal a p q).mpr valid
  | concat middle left right leftIH rightIH =>
    exact (machine.word_summary_concat left.word_well_matched right.word_well_matched p q).mpr
      ⟨middle, leftIH valid.1, rightIH valid.2⟩
  | wrap c r entry exit mark inner ih =>
    exact (machine.word_summary_wrap inner.word_well_matched c r p q).mpr
      ⟨entry, exit, mark, valid.1, ih valid.2.1, valid.2.2⟩

end SaturationRecipe

/-- Math Workspace anchor: h-4c027a91b3d40e64 (witnessLengthBound). -/
def witnessLengthBound (round : ℕ) : ℕ := 3 * 2 ^ round - 2

/-- Math Workspace anchor: h-4c027a91b3d40e64 (witness_length_bound_succ). -/
theorem witness_length_bound_succ (n : ℕ) :
    witnessLengthBound (n + 1) = 2 * witnessLengthBound n + 2 := by
  simp only [witnessLengthBound, pow_succ]
  have positive : 0 < (2 : ℕ) ^ n := Nat.pow_pos (by decide)
  omega

namespace VPA

variable (machine : VPA C R I Q G) (search : SaturationSearch C R I Q G)
variable [DecidableEq Q] [DecidableEq G]

private theorem seed_witness_valid {p q : Q} {recipe : SaturationRecipe C R I Q G}
    (selected : machine.seedWitnesses search p q = some recipe) :
    recipe.Valid machine p q ∧ recipe.word.length ≤ 1 := by
  obtain ⟨rule, member, reads⟩ := chosen_rule_mem selected
  rcases (search.mem_seed_rules rule).mp member with rfl | ⟨a, rfl⟩
  · by_cases same : p = q
    · simp [SaturationRule.construct, same] at reads
      subst recipe
      exact ⟨same, by simp [SaturationRecipe.word]⟩
    · simp [SaturationRule.construct, same] at reads
  · by_cases moves : q ∈ machine.onInternal p a
    · simp [SaturationRule.construct, moves] at reads
      subst recipe
      exact ⟨moves, by simp [SaturationRecipe.word]⟩
    · simp [SaturationRule.construct, moves] at reads

private theorem grow_witness_valid (previous : WitnessTable C R I Q G) (bound : ℕ)
    (older : ∀ p q recipe, previous p q = some recipe →
      recipe.Valid machine p q ∧ recipe.word.length ≤ bound)
    {p q : Q} {recipe : SaturationRecipe C R I Q G}
    (selected : machine.growWitnesses search previous p q = some recipe) :
    recipe.Valid machine p q ∧ recipe.word.length ≤ 2 * bound + 2 := by
  cases existing : previous p q with
  | some recorded =>
    have same : recorded = recipe := by simpa [growWitnesses, existing] using selected
    subst recipe
    obtain ⟨valid, short⟩ := older p q recorded existing
    exact ⟨valid, by omega⟩
  | none =>
    simp only [growWitnesses, existing, Option.orElse_none] at selected
    obtain ⟨rule, member, reads⟩ := chosen_rule_mem selected
    rcases (search.mem_grow_rules rule).mp member with ⟨s, rfl⟩ | ⟨c, r, entry, exit, mark, rfl⟩
    · change (previous p s).bind (fun left => (previous s q).map (.concat s left)) = some recipe at reads
      obtain ⟨left, first, tail⟩ := Option.bind_eq_some_iff.mp reads
      obtain ⟨right, second, rfl⟩ := Option.map_eq_some_iff.mp tail
      obtain ⟨leftValid, leftShort⟩ := older p s left first
      obtain ⟨rightValid, rightShort⟩ := older s q right second
      refine ⟨⟨leftValid, rightValid⟩, ?_⟩
      simp only [SaturationRecipe.word, List.length_append]
      omega
    · by_cases moves : (entry, mark) ∈ machine.onCall p c ∧ q ∈ machine.onReturn exit r mark
      · simp only [SaturationRule.construct, if_pos moves, Option.map_eq_some_iff] at reads
        obtain ⟨inner, inside, rfl⟩ := reads
        obtain ⟨valid, short⟩ := older entry exit inner inside
        refine ⟨⟨moves.1, valid, moves.2⟩, ?_⟩
        simp only [SaturationRecipe.word, List.length_cons, List.length_append, List.length_nil]
        omega
      · simp [SaturationRule.construct, moves] at reads

/-- Math Workspace anchor: h-4c027a91b3d40e64 (round_witness_valid). -/
theorem round_witness_valid (n : ℕ) {p q : Q} {recipe : SaturationRecipe C R I Q G}
    (selected : machine.saturationRound search n p q = some recipe) :
    recipe.Valid machine p q ∧ recipe.word.length ≤ witnessLengthBound n := by
  induction n generalizing p q recipe with
  | zero => exact machine.seed_witness_valid search selected
  | succ n ih =>
    rw [witness_length_bound_succ]
    exact machine.grow_witness_valid search _ _ (fun _ _ _ found => ih found) selected

variable [Fintype Q]

/-- Math Workspace anchor: h-4c027a91b3d40e64 (mem_round_zero_iff). -/
theorem mem_round_zero_iff (p q : Q) :
    (p, q) ∈ machine.roundPairs search 0 ↔ p = q ∨ ∃ a, q ∈ machine.onInternal p a :=
  (machine.mem_round_pairs_iff search 0 p q).trans (machine.exists_seed_witness_iff search p q)

/-- Math Workspace anchor: h-4c027a91b3d40e64 (mem_round_succ_iff). -/
theorem mem_round_succ_iff (n : ℕ) (p q : Q) :
    (p, q) ∈ machine.roundPairs search (n + 1) ↔
      (p, q) ∈ machine.roundPairs search n ∨
      (∃ s, (p, s) ∈ machine.roundPairs search n ∧ (s, q) ∈ machine.roundPairs search n) ∨
      (∃ c r entry exit mark, (entry, mark) ∈ machine.onCall p c ∧
        (entry, exit) ∈ machine.roundPairs search n ∧ q ∈ machine.onReturn exit r mark) := by
  simp only [machine.mem_round_pairs_iff, saturationRound, machine.exists_grow_witness_iff]
  constructor
  · rintro (kept | ⟨s, left, right, first, second⟩ | ⟨c, r, entry, exit, mark, inner, push, inside, pop⟩)
    · exact Or.inl kept
    · exact Or.inr (Or.inl ⟨s, ⟨left, first⟩, ⟨right, second⟩⟩)
    · exact Or.inr (Or.inr ⟨c, r, entry, exit, mark, push, ⟨inner, inside⟩, pop⟩)
  · rintro (kept | ⟨s, ⟨left, first⟩, ⟨right, second⟩⟩ | ⟨c, r, entry, exit, mark, push, ⟨inner, inside⟩, pop⟩)
    · exact Or.inl kept
    · exact Or.inr (Or.inl ⟨s, left, right, first, second⟩)
    · exact Or.inr (Or.inr ⟨c, r, entry, exit, mark, inner, push, inside, pop⟩)

/-- Math Workspace anchor: h-4c027a91b3d40e64 (table_fixed_of_pairs_fixed). -/
theorem table_fixed_of_pairs_fixed {n : ℕ} (fixed : machine.roundPairs search n = machine.roundPairs search (n + 1)) :
    machine.saturationRound search (n + 1) = machine.saturationRound search n := by
  funext p q
  cases already : machine.saturationRound search n p q with
  | some recipe => exact machine.grow_preserves_witness search _ already
  | none =>
    cases after : machine.saturationRound search (n + 1) p q with
    | none => rfl
    | some recipe =>
      have present := (machine.mem_round_pairs_iff search (n + 1) p q).mpr ⟨recipe, after⟩
      rw [← fixed] at present
      obtain ⟨_, found⟩ := (machine.mem_round_pairs_iff search n p q).mp present
      simp [already] at found

omit [Fintype Q] in
/-- Math Workspace anchor: h-4c027a91b3d40e64 (fixed_round_persists). -/
theorem fixed_round_persists {n m : ℕ} (earlier : n ≤ m)
    (fixed : machine.saturationRound search (n + 1) = machine.saturationRound search n) :
    machine.saturationRound search (m + 1) = machine.saturationRound search m := by
  induction earlier with
  | refl => exact fixed
  | step _ ih =>
    rw [saturationRound, ih]
    exact ih

/-- Math Workspace anchor: h-4c027a91b3d40e64 (saturation_fixed_at_card). -/
theorem saturation_fixed_at_card :
    machine.saturationRound search (Fintype.card Q ^ 2 + 1) =
      machine.saturationRound search (Fintype.card Q ^ 2) := by
  let limit := Fintype.card Q ^ 2
  by_contra notFixed
  have increase (n : ℕ) (early : n ≤ limit) :
      (machine.roundPairs search n).card < (machine.roundPairs search (n + 1)).card := by
    apply Finset.card_lt_card
    refine ssubset_iff_subset_ne.mpr ⟨machine.round_pairs_mono search (Nat.le_succ n), ?_⟩
    intro same
    exact notFixed (machine.fixed_round_persists search early (machine.table_fixed_of_pairs_fixed search same))
  have lower (n : ℕ) (within : n ≤ limit + 1) : n ≤ (machine.roundPairs search n).card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have grows := increase n (by omega)
      have enough := ih (by omega)
      omega
  have upper : (machine.roundPairs search (limit + 1)).card ≤ limit := by
    calc
      _ ≤ (Finset.univ : Finset (Q × Q)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = limit := by simp [limit, Fintype.card_prod, pow_two]
  have enough := lower (limit + 1) (Nat.le_refl _)
  omega

/-- Math Workspace anchor: h-4c027a91b3d40e64 (saturatedPairs). -/
def saturatedPairs : Summary Q := machine.roundPairs search (Fintype.card Q ^ 2)

/-- Math Workspace anchor: h-4c027a91b3d40e64 (saturated_pairs_fixed). -/
theorem saturated_pairs_fixed :
    machine.roundPairs search (Fintype.card Q ^ 2 + 1) = machine.saturatedPairs search := by
  ext pair
  rcases pair with ⟨p, q⟩
  rw [saturatedPairs, machine.mem_round_pairs_iff, machine.mem_round_pairs_iff, machine.saturation_fixed_at_card search]

end VPA

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
