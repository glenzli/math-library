import MathLibrary.MathematicalComputerScience.ResidualLanguageExamples

/-!
Exact future languages of the alternating-pair machine and of the extra
accepting state in the parity exercise.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

/-- Math Workspace anchor: h-24bc1df735141e3f (waitingForB). -/
def waitingForB : Language Bool :=
  {word | ∃ tail ∈ alternating_pairs, word = true :: tail}

private theorem alternating_sink_stays (word : List Bool) :
    alternating_pair_dfa.evalFrom .sink word = .sink := by
  induction word with
  | nil => rfl
  | cons a rest ih => cases a <;> exact ih

/-- Math Workspace anchor: h-24bc1df735141e3f (alternating_residual_for_prefix). -/
theorem alternating_residual_for_prefix (prefixWord : List Bool) :
    alternating_pairs.leftQuotient prefixWord =
      match alternating_pair_dfa.eval prefixWord with
      | .expectA => alternating_pairs
      | .expectB => waitingForB
      | .sink => (0 : Language Bool) := by
  have fromState : alternating_pairs.leftQuotient prefixWord =
      alternating_pair_dfa.acceptsFrom (alternating_pair_dfa.eval prefixWord) := by
    rw [← alternating_dfa_accepts,Language.leftQuotient_accepts_apply]
  rw [fromState]
  cases found : alternating_pair_dfa.eval prefixWord with
  | expectA =>
    ext word
    exact (alternating_eval_iff word).1
  | expectB =>
    ext word
    change alternating_pair_dfa.evalFrom .expectB word = .expectA ↔
      ∃ tail ∈ alternating_pairs, word = true :: tail
    rw [(alternating_eval_iff word).2]
    constructor
    · rintro ⟨n,equal⟩
      exact ⟨word_power [false,true] n,⟨n,rfl⟩,equal⟩
    · rintro ⟨tail,⟨n,rfl⟩,equal⟩
      exact ⟨n,equal⟩
  | sink =>
    ext word
    change alternating_pair_dfa.evalFrom .sink word = .expectA ↔ False
    simp [alternating_sink_stays]

/-- Math Workspace anchor: h-24bc1df735141e3f (alternating_residual_forms). -/
theorem alternating_residual_forms :
    alternating_pairs.leftQuotient [] = alternating_pairs ∧
      alternating_pairs.leftQuotient [false] = waitingForB ∧
      alternating_pairs.leftQuotient [true] = 0 :=
  ⟨alternating_residual_for_prefix [],alternating_residual_for_prefix [false],
    alternating_residual_for_prefix [true]⟩

/-- Math Workspace anchor: h-c74d3eedc127d577 (parity_extra_future_is_no_residual). -/
theorem parity_extra_future_is_no_residual (word : List Bool) :
    parity_with_unreachable_accepting.acceptsFrom none ≠ one_count_dfa.accepts.leftQuotient word := by
  intro same
  have acceptsEvery := parity_unreachable_accepting_behaviors.2.2
  have emptyAccepted := acceptsEvery []
  have oneAccepted := acceptsEvery [true]
  rw [same,Language.leftQuotient_accepts_apply] at emptyAccepted oneAccepted
  change one_count_dfa.eval word = 1 at emptyAccepted
  change one_count_dfa.step (one_count_dfa.eval word) true = 1 at oneAccepted
  rw [emptyAccepted] at oneAccepted
  exact (by decide : one_count_dfa.step 1 true ≠ 1) oneAccepted

/-- Math Workspace anchor: h-c74d3eedc127d577 (parity_extra_accepts_from_no_initial_history). -/
theorem parity_extra_accepts_from_no_initial_history :
    parity_with_unreachable_accepting.acceptsFrom none ∉
      Set.range one_count_dfa.accepts.leftQuotient := by
  rintro ⟨word,equal⟩
  exact parity_extra_future_is_no_residual word equal.symm

end MathLibrary.MathematicalComputerScience
