import MathLibrary.MathematicalComputerScience.PumpingLemma

/-!
# Alternating pairs and two different cuts of the same word language

The same regular language exhibits a failed legal cut at every positive bound
and a uniform successful strategy at bound two.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

inductive AlternatingState
  | expectA
  | expectB
  | sink
  deriving DecidableEq, Fintype

/-- Accept exactly complete pairs: a false letter followed by a true letter. -/
def alternating_pair_dfa : DFA Bool AlternatingState where
  start := .expectA
  accept := {.expectA}
  step
  | .expectA, false => .expectB
  | .expectB, true => .expectA
  | _, _ => .sink

def alternating_pairs : Language Bool := {word | ∃ n, word = word_power [false, true] n}

private theorem alternating_pair_sink_eval (word : List Bool) :
    alternating_pair_dfa.evalFrom .sink word = .sink := by
  induction word with
  | nil => rfl
  | cons a word ih =>
    cases a <;> exact ih

private theorem alternating_nonempty_pair_word (a : Bool) (word : List Bool) :
    a :: word ∈ alternating_pairs ↔ a = false ∧ ∃ n, word = true :: word_power [false, true] n := by
  constructor
  · rintro ⟨n, equal⟩
    cases n with
    | zero => simp at equal
    | succ n =>
      rw [word_power_succ_left] at equal
      obtain ⟨head, tail⟩ := List.cons.inj equal
      exact ⟨head, n, tail⟩
  · rintro ⟨rfl, n, rfl⟩
    exact ⟨n + 1, (word_power_succ_left [false, true] n).symm⟩

private theorem alternating_second_letter (a : Bool) (word : List Bool) :
    (∃ n, a :: word = true :: word_power [false, true] n) ↔ a = true ∧ word ∈ alternating_pairs := by
  constructor
  · rintro ⟨n, equal⟩
    exact ⟨(List.cons.inj equal).1, n, (List.cons.inj equal).2⟩
  · rintro ⟨rfl, n, rfl⟩
    exact ⟨n, rfl⟩

theorem alternating_eval_iff (word : List Bool) :
    (alternating_pair_dfa.evalFrom .expectA word = .expectA ↔ word ∈ alternating_pairs) ∧
    (alternating_pair_dfa.evalFrom .expectB word = .expectA ↔
      ∃ n, word = true :: word_power [false, true] n) := by
  induction word with
  | nil =>
    exact ⟨iff_of_true rfl ⟨0, rfl⟩, by simp [DFA.evalFrom_nil]⟩
  | cons a word ih =>
    rw [alternating_nonempty_pair_word, alternating_second_letter]
    simp only [DFA.evalFrom_cons]
    cases a
    · refine ⟨by simpa using ih.2, ?_⟩
      change (alternating_pair_dfa.evalFrom .sink word = .expectA) ↔ _
      simp [alternating_pair_sink_eval]
    · refine ⟨?_, by simpa using ih.1⟩
      change (alternating_pair_dfa.evalFrom .sink word = .expectA) ↔ _
      simp [alternating_pair_sink_eval]

theorem alternating_dfa_accepts : alternating_pair_dfa.accepts = alternating_pairs := by
  ext word
  exact (alternating_eval_iff word).1

/-- Math Workspace anchor: h-8150eef11f678b60 (The concrete three-state machine recognizes whole pairs). -/
theorem alternating_pairs_is_regular : alternating_pairs.IsRegular :=
  ⟨AlternatingState, inferInstance, alternating_pair_dfa, alternating_dfa_accepts⟩

/-- Math Workspace anchor: h-8150eef11f678b60 (A legal bad cut for every positive bound). -/
theorem alternating_bad_cut_for_every_bound (p : ℕ) (positive : 0 < p) :
    let word := word_power [false, true] p
    let z := true :: word_power [false, true] (p - 1)
    word ∈ alternating_pairs ∧ p ≤ word.length ∧ PumpCut p word [] [false] z ∧
      ([] ++ word_power [false] 0 ++ z) ∉ alternating_pairs := by
  dsimp only
  refine ⟨⟨p, rfl⟩, by simp; omega, ⟨?_, positive, by decide⟩, ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
    exact word_power_succ_left [false, true] n
  · simp [alternating_nonempty_pair_word]

/-- Math Workspace anchor: h-8150eef11f678b60 (Pump a whole pair uniformly at bound two). -/
theorem alternating_pairs_pumps_at_two : PumpsAt alternating_pairs 2 := by
  refine ⟨by decide, ?_⟩
  intro word member long
  obtain ⟨n, rfl⟩ := member
  cases n with
  | zero => simp at long
  | succ n =>
    refine ⟨[], [false, true], word_power [false, true] n,
      ⟨word_power_succ_left [false, true] n, by decide, by decide⟩, ?_⟩
    intro i
    exact ⟨i + n, (word_power_add [false, true] i n).symm⟩

end MathLibrary.MathematicalComputerScience
