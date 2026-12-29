import MathLibrary.MathematicalComputerScience.AlternatingWordDFA
import MathLibrary.MathematicalComputerScience.FiniteWordLanguages
import MathLibrary.MathematicalComputerScience.ParityProducts
import MathLibrary.MathematicalComputerScience.ResidualDFAMinimality

/-!
# Concrete residual languages

Two residue classes suffice to count ones modulo two. The alternating pair
machine has three different future behaviors, while equal binary blocks
have infinitely many. An added accepting state can be unreachable from the
initial state and hence contribute no residual of the recognized language.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

theorem residual_card_of_reachable_distinct {α σ : Type*} [Finite σ] (M : DFA α σ)
    (reachable : Function.Surjective M.eval) (distinct : Function.Injective M.acceptsFrom) :
    Nat.card (Set.range M.accepts.leftQuotient) = Nat.card σ := by
  let residual (q : σ) : Set.range M.accepts.leftQuotient :=
    ⟨M.acceptsFrom q, by
      obtain ⟨word, reaches⟩ := reachable q
      exact ⟨word, by rw [Language.leftQuotient_accepts_apply, reaches]⟩⟩
  refine (Nat.card_eq_of_bijective residual ⟨?_, ?_⟩).symm
  · exact fun _ _ same => distinct (congrArg Subtype.val same)
  · intro state
    obtain ⟨word, reached⟩ := state.property
    exact ⟨M.eval word, Subtype.ext ((Language.leftQuotient_accepts_apply M word).symm.trans reached)⟩

/-- Math Workspace anchor: h-b538167ac75bf513 (Two residual languages classified by parity). -/
theorem odd_ones_residual (word : List Bool) :
    one_count_dfa.accepts.leftQuotient word =
      {tail | tail.countP (fun a => a == true) % 2 = 1 - word.countP (fun a => a == true) % 2} := by
  ext tail
  rw [Language.mem_leftQuotient]
  change (count_dfa 2 (fun a => a == true) 1).eval (word ++ tail) = 1 ↔ _
  rw [← Fin.val_inj, count_dfa_eval_val, List.countP_append]
  change (word.countP (fun a => a == true) + tail.countP (fun a => a == true)) % 2 = 1 ↔
    tail.countP (fun a => a == true) % 2 = 1 - word.countP (fun a => a == true) % 2
  omega

/-- Math Workspace anchor: h-b538167ac75bf513 (Exactly two residuals for odd parity). -/
theorem odd_ones_residual_card : Nat.card (Set.range one_count_dfa.accepts.leftQuotient) = 2 := by
  rw [residual_card_of_reachable_distinct]
  · simp
  · intro q
    fin_cases q
    · exact ⟨[], rfl⟩
    · exact ⟨[true], rfl⟩
  · intro q r same
    have empty : q = 1 ↔ r = 1 :=
      Iff.of_eq (congrArg (fun lang : Language Bool => ([] : List Bool) ∈ lang) same)
    fin_cases q <;> fin_cases r <;> simp_all

/-- Math Workspace anchor: h-24bc1df735141e3f (All three reachable states and their distinguishing suffixes). -/
theorem alternating_residual_representatives :
    alternating_pair_dfa.eval [] = .expectA ∧
    alternating_pair_dfa.eval [false] = .expectB ∧
    alternating_pair_dfa.eval [true] = .sink ∧
    ([] : List Bool) ∈ alternating_pair_dfa.acceptsFrom .expectA ∧
    ([] : List Bool) ∉ alternating_pair_dfa.acceptsFrom .expectB ∧
    ([] : List Bool) ∉ alternating_pair_dfa.acceptsFrom .sink ∧
    [true] ∈ alternating_pair_dfa.acceptsFrom .expectB ∧
    [true] ∉ alternating_pair_dfa.acceptsFrom .sink := by
  exact ⟨rfl, rfl, rfl, rfl, fun h => AlternatingState.noConfusion h,
    fun h => AlternatingState.noConfusion h, rfl, fun h => AlternatingState.noConfusion h⟩

/-- Math Workspace anchor: h-24bc1df735141e3f (Exactly three residuals for alternating pairs). -/
theorem alternating_residual_card : Nat.card (Set.range alternating_pairs.leftQuotient) = 3 := by
  rw [← alternating_dfa_accepts, residual_card_of_reachable_distinct]
  · rw [Nat.card_eq_fintype_card]
    decide
  · intro q
    cases q
    · exact ⟨[], rfl⟩
    · exact ⟨[false], rfl⟩
    · exact ⟨[true], rfl⟩
  · intro q r same
    have empty : ([] : List Bool) ∈ alternating_pair_dfa.acceptsFrom q ↔
        ([] : List Bool) ∈ alternating_pair_dfa.acceptsFrom r :=
      Iff.of_eq (congrArg (fun lang : Language Bool => ([] : List Bool) ∈ lang) same)
    have b : [true] ∈ alternating_pair_dfa.acceptsFrom q ↔
        [true] ∈ alternating_pair_dfa.acceptsFrom r :=
      Iff.of_eq (congrArg (fun lang : Language Bool => [true] ∈ lang) same)
    obtain ⟨_, _, _, emptyA, notEmptyB, notEmptySink, bB, notBSink⟩ :=
      alternating_residual_representatives
    cases q <;> cases r <;>
      first
      | rfl
      | exact (notEmptyB (empty.mp emptyA)).elim
      | exact (notEmptySink (empty.mp emptyA)).elim
      | exact (notEmptyB (empty.mpr emptyA)).elim
      | exact (notEmptySink (empty.mpr emptyA)).elim
      | exact (notBSink (b.mp bB)).elim
      | exact (notBSink (b.mpr bB)).elim

/-- Math Workspace anchor: h-8eebca917c9489f4 (Right residual equality need not persist after prepending). -/
theorem alternating_prefix_right_congruence_need_not_be_left :
    alternating_pairs.leftQuotient [] = alternating_pairs.leftQuotient [false, true] ∧
      alternating_pairs.leftQuotient [false] ≠ alternating_pairs.leftQuotient [false, false, true] := by
  rw [← alternating_dfa_accepts]
  simp only [Language.leftQuotient_accepts_apply]
  refine ⟨rfl, ?_⟩
  intro same
  have b := Iff.of_eq (congrArg (fun lang : Language Bool => [true] ∈ lang) same)
  change AlternatingState.expectA = .expectA ↔ AlternatingState.sink = .expectA at b
  exact AlternatingState.noConfusion (b.mp rfl)

theorem balanced_block_residuals_injective :
    Function.Injective (fun n : ℕ => equal_binary_blocks.leftQuotient (List.replicate n false)) := by
  intro i j same
  have accepted : List.replicate i true ∈ equal_binary_blocks.leftQuotient (List.replicate i false) :=
    (binary_block_mem_equal_iff i i).mpr rfl
  change equal_binary_blocks.leftQuotient (List.replicate i false) =
    equal_binary_blocks.leftQuotient (List.replicate j false) at same
  rw [same] at accepted
  exact ((binary_block_mem_equal_iff j i).mp accepted).symm

/-- Math Workspace anchor: h-9d08ccf0d1c42516 (Equal blocks have infinitely many left quotients). -/
theorem balanced_blocks_infinite_residuals :
    (Set.range equal_binary_blocks.leftQuotient).Infinite := by
  rw [← Set.not_finite]
  intro finite
  letI := finite.to_subtype
  let residual (i : ℕ) : Set.range equal_binary_blocks.leftQuotient :=
    ⟨equal_binary_blocks.leftQuotient (List.replicate i false), List.replicate i false, rfl⟩
  letI : Finite ℕ := Finite.of_injective residual
    (fun _ _ same => balanced_block_residuals_injective (congrArg Subtype.val same))
  exact not_finite ℕ

/-- Math Workspace anchor: h-9d08ccf0d1c42516 (The residual criterion rules out regularity). -/
theorem balanced_blocks_not_regular_by_residuals : ¬ equal_binary_blocks.IsRegular := by
  intro regular
  exact balanced_blocks_infinite_residuals regular.finite_range_leftQuotient

/-- Add an accepting absorbing state with no transitions into it from the old states. -/
def parity_with_unreachable_accepting : DFA Bool (Option (Fin 2)) where
  start := some one_count_dfa.start
  step := fun q a => q.map (fun old => one_count_dfa.step old a)
  accept := {q | q = none ∨ q = some 1}

theorem parity_with_unreachable_eval (word : List Bool) :
    parity_with_unreachable_accepting.eval word = some (one_count_dfa.eval word) := by
  induction word using List.reverseRecOn with
  | nil => rfl
  | append_singleton word a ih =>
    simp only [DFA.eval_append_singleton, ih]
    rfl

/-- Math Workspace anchor: h-c74d3eedc127d577 (An unreachable accepting state leaves the language unchanged). -/
theorem parity_unreachable_accepting_behaviors :
    parity_with_unreachable_accepting.accepts = one_count_dfa.accepts ∧
      (¬ ∃ word, parity_with_unreachable_accepting.eval word = none) ∧
      (∀ word : List Bool, word ∈ parity_with_unreachable_accepting.acceptsFrom none) := by
  refine ⟨?_, ?_, ?_⟩
  · ext word
    rw [DFA.mem_accepts, parity_with_unreachable_eval]
    change (some (one_count_dfa.eval word) = none ∨ some (one_count_dfa.eval word) = some 1) ↔
      one_count_dfa.eval word = 1
    simp
  · rintro ⟨word, reaches⟩
    rw [parity_with_unreachable_eval] at reaches
    cases reaches
  · intro word
    have stays : parity_with_unreachable_accepting.evalFrom none word = none := by
      induction word with
      | nil => rfl
      | cons a word ih => exact ih
    rw [DFA.mem_acceptsFrom, stays]
    exact Or.inl rfl

/-- Math Workspace anchor: h-c74d3eedc127d577 (The reachable restriction recovers precisely two states). -/
theorem parity_without_unreachable_accepting :
    (reachable_dfa parity_with_unreachable_accepting).accepts = one_count_dfa.accepts ∧
      Nat.card (Set.range parity_with_unreachable_accepting.eval) = 2 := by
  refine ⟨(reachable_dfa_accepts _).trans parity_unreachable_accepting_behaviors.1, ?_⟩
  let old (q : Fin 2) : Set.range parity_with_unreachable_accepting.eval :=
    ⟨some q, by
      fin_cases q
      · exact ⟨[], rfl⟩
      · exact ⟨[true], rfl⟩⟩
  have bijective : Function.Bijective old := by
    constructor
    · intro p q same
      exact Option.some.inj (congrArg Subtype.val same)
    · rintro ⟨q, word, rfl⟩
      exact ⟨one_count_dfa.eval word,
        Subtype.ext (parity_with_unreachable_eval word).symm⟩
  rw [← Nat.card_eq_of_bijective old bijective]
  simp

theorem empty_alphabet_residual_card (L : Language Empty) :
    Nat.card (Set.range L.leftQuotient) = 1 := by
  letI : Nonempty (Set.range L.leftQuotient) := ⟨⟨L, [], rfl⟩⟩
  have allEmpty (prefixWord : List Empty) : prefixWord = [] := by
    cases prefixWord with
    | nil => rfl
    | cons a _ => exact a.elim
  letI : Subsingleton (Set.range L.leftQuotient) := ⟨by
    rintro ⟨left, p, rfl⟩ ⟨right, q, rfl⟩
    rw [allEmpty p, allEmpty q]⟩
  exact Nat.card_unique

end MathLibrary.MathematicalComputerScience
