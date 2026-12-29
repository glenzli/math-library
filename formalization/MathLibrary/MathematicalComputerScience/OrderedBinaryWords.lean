import MathLibrary.MathematicalComputerScience.BinaryPumpingExamples

/-!
# Ordered blocks and equal letter counts

The three-state DFA recognizes words whose false letters precede their true
letters. Intersecting its language with the equal-count language forces both
blocks to have the same length.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

inductive OrderedBlockState
  | beforeB
  | afterB
  | sink
  deriving DecidableEq, Fintype

def ordered_blocks_dfa : DFA Bool OrderedBlockState where
  start := .beforeB
  accept := {state | state ≠ .sink}
  step
  | .beforeB, false => .beforeB
  | .beforeB, true => .afterB
  | .afterB, true => .afterB
  | _, _ => .sink

def ordered_binary_blocks : Language Bool := binary_block_language (fun _ _ => True)

private theorem ordered_false_cons_iff (word : List Bool) :
    false :: word ∈ ordered_binary_blocks ↔ word ∈ ordered_binary_blocks := by
  constructor
  · rintro ⟨m, n, equal, _⟩
    cases m with
    | zero =>
      cases n with
      | zero => cases equal
      | succ n => simp [List.replicate_succ] at equal
    | succ m => exact ⟨m, n, (List.cons.inj equal).2, trivial⟩
  · rintro ⟨m, n, rfl, _⟩
    exact ⟨m + 1, n, rfl, trivial⟩

private theorem ordered_true_cons_iff (word : List Bool) :
    true :: word ∈ ordered_binary_blocks ↔ ∃ n, word = List.replicate n true := by
  constructor
  · rintro ⟨m, n, equal, _⟩
    cases m with
    | zero =>
      cases n with
      | zero => cases equal
      | succ n => exact ⟨n, (List.cons.inj equal).2⟩
    | succ m => simp [List.replicate_succ] at equal
  · rintro ⟨n, rfl⟩
    exact ⟨0, n + 1, rfl, trivial⟩

private theorem all_true_cons_iff (a : Bool) (word : List Bool) :
    (∃ n, a :: word = List.replicate n true) ↔ a = true ∧ ∃ n, word = List.replicate n true := by
  constructor
  · rintro ⟨n, equal⟩
    cases n with
    | zero => cases equal
    | succ n =>
      obtain ⟨head, tail⟩ := List.cons.inj equal
      exact ⟨head, n, tail⟩
  · rintro ⟨rfl, n, rfl⟩
    exact ⟨n + 1, rfl⟩

private theorem ordered_sink_eval (word : List Bool) :
    ordered_blocks_dfa.evalFrom .sink word = .sink := by
  induction word with
  | nil => rfl
  | cons a word ih => cases a <;> exact ih

theorem ordered_blocks_eval_iff (word : List Bool) :
    (ordered_blocks_dfa.evalFrom .beforeB word ≠ .sink ↔ word ∈ ordered_binary_blocks) ∧
    (ordered_blocks_dfa.evalFrom .afterB word ≠ .sink ↔ ∃ n, word = List.replicate n true) := by
  induction word with
  | nil =>
    exact ⟨iff_of_true (by decide) ⟨0, 0, rfl, trivial⟩, iff_of_true (by decide) ⟨0, rfl⟩⟩
  | cons a word ih =>
    simp only [all_true_cons_iff, DFA.evalFrom_cons]
    cases a
    · rw [ordered_false_cons_iff]
      refine ⟨ih.1, ?_⟩
      change (ordered_blocks_dfa.evalFrom .sink word ≠ .sink) ↔ _
      simp [ordered_sink_eval]
    · rw [ordered_true_cons_iff]
      exact ⟨ih.2, by simpa using ih.2⟩

/-- Math Workspace anchor: h-25ad14653f1379c0 (The ordered two-block DFA recognizes the specified language). -/
theorem ordered_blocks_dfa_accepts : ordered_blocks_dfa.accepts = ordered_binary_blocks := by
  ext word
  exact (ordered_blocks_eval_iff word).1

def equal_letter_counts : Language Bool := {word | word.count false = word.count true}

theorem equal_counts_inter_ordered_blocks :
    equal_letter_counts ⊓ ordered_binary_blocks = equal_binary_blocks := by
  ext word
  change (word.count false = word.count true ∧ word ∈ ordered_binary_blocks) ↔
    word ∈ equal_binary_blocks
  constructor
  · rintro ⟨counts, m, n, rfl, _⟩
    apply (binary_block_mem_equal_iff m n).mpr
    simpa [List.count_replicate] using counts
  · rintro ⟨n, rfl⟩
    exact ⟨by simp [List.count_replicate], n, n, rfl, trivial⟩

/-- Math Workspace anchor: h-25ad14653f1379c0 (The equal-count language fails regularity by intersection). -/
theorem equal_letter_counts_not_regular : ¬ equal_letter_counts.IsRegular := by
  intro regular
  have orderedRegular : ordered_binary_blocks.IsRegular :=
    ⟨OrderedBlockState, inferInstance, ordered_blocks_dfa, ordered_blocks_dfa_accepts⟩
  have both := regular.inf orderedRegular
  rw [equal_counts_inter_ordered_blocks] at both
  exact equal_binary_blocks_not_regular_by_pumping both

end MathLibrary.MathematicalComputerScience
