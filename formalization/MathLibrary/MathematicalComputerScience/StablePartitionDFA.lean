import MathLibrary.MathematicalComputerScience.DFAPartitionRefinement

/-!
# The machine on stable partition classes

For a reachable DFA, a full residual and its finite-depth class at a
stable round determine each other. Transporting the canonical residual
machine along this equivalence realizes the partition quotient.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

variable {α σ : Type*}

private def residual_to_refinement (M : DFA α σ) (k : ℕ)
    (residual : Set.range M.accepts.leftQuotient) :
    Set.range (bounded_suffix_behavior M k) :=
  ⟨{word | word.length ≤ k ∧ word ∈ residual.val}, by
    obtain ⟨prefixWord, represents⟩ := residual.property
    use M.eval prefixWord
    rw [← represents, Language.leftQuotient_accepts_apply]
    rfl⟩

theorem residual_to_refinement_eval (M : DFA α σ) (k : ℕ) (word : List α) :
    residual_to_refinement M k (M.accepts.toDFA.eval word) =
      Set.rangeFactorization (bounded_suffix_behavior M k) (M.eval word) := by
  apply Subtype.ext
  change {tail | tail.length ≤ k ∧ tail ∈ (M.accepts.toDFA.eval word).val} =
    bounded_suffix_behavior M k (M.eval word)
  rw [residual_dfa_eval, Language.leftQuotient_accepts_apply]
  rfl

private theorem residual_to_refinement_bijective (M : DFA α σ) (k : ℕ)
    (stable : StableRefinement M k) (reachable : Function.Surjective M.eval) :
    Function.Bijective (residual_to_refinement M k) := by
  constructor
  · rintro ⟨left, x, rfl⟩ ⟨right, y, rfl⟩ same
    have sameClasses : SameThrough M k (M.eval x) (M.eval y) := by
      have equality := congrArg Subtype.val same
      change {tail | tail.length ≤ k ∧ tail ∈ M.accepts.leftQuotient x} =
        {tail | tail.length ≤ k ∧ tail ∈ M.accepts.leftQuotient y} at equality
      rw [Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply] at equality
      exact equality
    apply Subtype.ext
    change M.accepts.leftQuotient x = M.accepts.leftQuotient y
    rw [Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply]
    exact (stable_refinement_exact M k stable _ _).mp sameClasses
  · rintro ⟨_, q, rfl⟩
    obtain ⟨word, rfl⟩ := reachable q
    exact ⟨M.accepts.toDFA.eval word, residual_to_refinement_eval M k word⟩

noncomputable def stable_partition_dfa (M : DFA α σ) (k : ℕ)
    (stable : StableRefinement M k) (reachable : Function.Surjective M.eval) :
    DFA α (Set.range (bounded_suffix_behavior M k)) :=
  M.accepts.toDFA.reindex (Equiv.ofBijective _ (residual_to_refinement_bijective M k stable reachable))

/-- Math Workspace anchor: h-bf34cf40ec711344 (Stable classes form a quotient recognizing the same language). -/
theorem stable_partition_accepts (M : DFA α σ) (k : ℕ)
    (stable : StableRefinement M k) (reachable : Function.Surjective M.eval) :
    (stable_partition_dfa M k stable reachable).accepts = M.accepts := by
  rw [stable_partition_dfa, DFA.accepts_reindex, Language.accepts_toDFA]

theorem stable_partition_eval (M : DFA α σ) (k : ℕ)
    (stable : StableRefinement M k) (reachable : Function.Surjective M.eval) (word : List α) :
    (stable_partition_dfa M k stable reachable).eval word =
      Set.rangeFactorization (bounded_suffix_behavior M k) (M.eval word) := by
  rw [stable_partition_dfa, DFA.eval_reindex]
  exact residual_to_refinement_eval M k word

theorem stable_partition_step (M : DFA α σ) (k : ℕ)
    (stable : StableRefinement M k) (reachable : Function.Surjective M.eval) (q : σ) (a : α) :
    (stable_partition_dfa M k stable reachable).step
        (Set.rangeFactorization (bounded_suffix_behavior M k) q) a =
      Set.rangeFactorization (bounded_suffix_behavior M k) (M.step q a) := by
  obtain ⟨word, rfl⟩ := reachable q
  rw [← stable_partition_eval M k stable reachable word, ← DFA.eval_append_singleton,
    stable_partition_eval, DFA.eval_append_singleton]

theorem stable_partition_flag (M : DFA α σ) (k : ℕ)
    (stable : StableRefinement M k) (reachable : Function.Surjective M.eval) (q : σ) :
    Set.rangeFactorization (bounded_suffix_behavior M k) q ∈
        (stable_partition_dfa M k stable reachable).accept ↔ q ∈ M.accept := by
  obtain ⟨word, rfl⟩ := reachable q
  rw [← stable_partition_eval M k stable reachable word, ← DFA.mem_accepts, stable_partition_accepts]
  exact DFA.mem_accepts M

/-- Math Workspace anchor: h-bf34cf40ec711344 (The stable reachable partition attains the state minimum). -/
theorem stable_partition_minimal (M : DFA α σ) {τ : Type*} [Finite τ] (N : DFA α τ) (k : ℕ)
    (stable : StableRefinement M k) (reachable : Function.Surjective M.eval)
    (recognizes : N.accepts = M.accepts) :
    refinement_class_count M k ≤ Nat.card τ := by
  have count := Nat.card_eq_of_bijective _ (residual_to_refinement_bijective M k stable reachable)
  rw [refinement_class_count, ← count]
  exact residual_card_le_dfa_card N recognizes

end MathLibrary.MathematicalComputerScience
