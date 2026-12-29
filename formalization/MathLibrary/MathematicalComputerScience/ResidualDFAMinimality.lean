import MathLibrary.MathematicalComputerScience.ReachableDFA
import Mathlib.Computability.MyhillNerode
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ext

/-!
# Reachable states and the canonical residual DFA

Mathlib constructs the left-quotient machine and proves the regularity
criterion. The reachable-state map below supplies the cardinal lower bound
and identifies every smallest DFA with this canonical machine.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

universe u v w

variable {α : Type u} {σ : Type v} {L : Language α}

/-- Math Workspace anchor: h-7626dcb4b183cee5 (Distinguishable prefixes must reach distinct states). -/
theorem distinguishable_prefixes_reach_distinct_states {ι : Type w} (M : DFA α σ)
    (recognizes : M.accepts = L) (prefixWord : ι → List α)
    (distinct : Function.Injective (L.leftQuotient ∘ prefixWord)) :
    Function.Injective (M.eval ∘ prefixWord) := by
  intro i j sameState
  apply distinct
  change L.leftQuotient (prefixWord i) = L.leftQuotient (prefixWord j)
  rw [← recognizes, Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply]
  exact congrArg M.acceptsFrom sameState

theorem residual_dfa_eval (L : Language α) (word : List α) :
    (L.toDFA.eval word).val = L.leftQuotient word := by
  induction word using List.reverseRecOn with
  | nil => rfl
  | append_singleton word a ih =>
    rw [DFA.eval_append_singleton, Language.step_toDFA, ih, Language.leftQuotient_append]

/-- Send a reachable state to the residual of any reaching word. -/
def reachable_residual_map (M : DFA α σ) (recognizes : M.accepts = L)
    (q : Set.range M.eval) : Set.range L.leftQuotient :=
  ⟨M.acceptsFrom q.val, by
    obtain ⟨word, reaches⟩ := q.property
    exact ⟨word, by rw [← recognizes, Language.leftQuotient_accepts_apply, reaches]⟩⟩

theorem reachable_residual_map_surjective (M : DFA α σ) (recognizes : M.accepts = L) :
    Function.Surjective (reachable_residual_map M recognizes) := by
  intro residual
  obtain ⟨word, wordResidual⟩ := residual.property
  use ⟨M.eval word, word, rfl⟩
  apply Subtype.ext
  change M.acceptsFrom (M.eval word) = residual.val
  rwa [← Language.leftQuotient_accepts_apply, recognizes]

theorem reachable_residual_map_start (M : DFA α σ) (recognizes : M.accepts = L) :
    reachable_residual_map M recognizes (reachable_dfa M).start = L.toDFA.start := by
  apply Subtype.ext
  have fromEmpty := Language.leftQuotient_accepts_apply M []
  simpa using fromEmpty.symm.trans (by simpa using recognizes)

theorem reachable_residual_map_step (M : DFA α σ) (recognizes : M.accepts = L)
    (q : Set.range M.eval) (a : α) :
    reachable_residual_map M recognizes ((reachable_dfa M).step q a) =
      L.toDFA.step (reachable_residual_map M recognizes q) a := by
  apply Subtype.ext
  ext tail
  change M.evalFrom (M.step q.val a) tail ∈ M.accept ↔
    M.evalFrom q.val (a :: tail) ∈ M.accept
  rw [DFA.evalFrom_cons]

theorem reachable_residual_map_accept (M : DFA α σ) (recognizes : M.accepts = L)
    (q : Set.range M.eval) :
    reachable_residual_map M recognizes q ∈ L.toDFA.accept ↔ q ∈ (reachable_dfa M).accept := by
  rfl

theorem residual_card_le_reachable_card (M : DFA α σ) [Finite σ] (recognizes : M.accepts = L) :
    Nat.card (Set.range L.leftQuotient) ≤ Nat.card (Set.range M.eval) :=
  Nat.card_le_card_of_surjective _ (reachable_residual_map_surjective M recognizes)

/-- Math Workspace anchor: h-d79c8bfc6b757c3c (The canonical residual-state lower bound). -/
theorem residual_card_le_dfa_card (M : DFA α σ) [Finite σ] (recognizes : M.accepts = L) :
    Nat.card (Set.range L.leftQuotient) ≤ Nat.card σ :=
  (residual_card_le_reachable_card M recognizes).trans
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

private theorem dfa_eq_of_fields {M N : DFA α σ} (step : M.step = N.step)
    (start : M.start = N.start) (accept : M.accept = N.accept) : M = N := by
  cases M
  cases N
  cases step
  cases start
  cases accept
  rfl

/-- Math Workspace anchor: h-d79c8bfc6b757c3c (A smallest DFA reindexes to the canonical residual DFA). -/
theorem minimum_dfa_is_residual (M : DFA α σ) [Finite σ] (recognizes : M.accepts = L)
    (minimum : Nat.card σ = Nat.card (Set.range L.leftQuotient)) :
    ∃ e : σ ≃ Set.range L.leftQuotient, M.reindex e = L.toDFA := by
  have fewer := residual_card_le_reachable_card M recognizes
  let includeState : Set.range M.eval → σ := Subtype.val
  have includeBijective := Function.Injective.bijective_of_nat_card_le
    (show Function.Injective includeState from Subtype.val_injective) (by rw [minimum]; exact fewer)
  let reachEquiv := Equiv.ofBijective includeState includeBijective
  have residualBijective := (reachable_residual_map_surjective M recognizes).bijective_of_nat_card_le
    (by rw [← minimum]; exact Nat.card_le_card_of_injective includeState Subtype.val_injective)
  let residualEquiv := Equiv.ofBijective _ residualBijective
  let e : σ ≃ Set.range L.leftQuotient := reachEquiv.symm.trans residualEquiv
  have equivalent (q : Set.range M.eval) : e q.val = reachable_residual_map M recognizes q := by
    change residualEquiv (reachEquiv.symm (reachEquiv q)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨e, ?_⟩
  apply dfa_eq_of_fields
  · funext q a
    let before := reachEquiv.symm (e.symm q)
    have sameBefore : before.val = e.symm q := reachEquiv.apply_symm_apply _
    have residualBefore : reachable_residual_map M recognizes before = q := by
      rw [← equivalent before, sameBefore, Equiv.apply_symm_apply]
    change e (M.step (e.symm q) a) = L.toDFA.step q a
    rw [← sameBefore]
    change e (((reachable_dfa M).step before a).val) = L.toDFA.step q a
    rw [equivalent, reachable_residual_map_step, residualBefore]
  · change e ((reachable_dfa M).start.val) = L.toDFA.start
    rw [equivalent, reachable_residual_map_start]
  · ext q
    change e.symm q ∈ M.accept ↔ q ∈ L.toDFA.accept
    let before := reachEquiv.symm (e.symm q)
    have sameBefore : before.val = e.symm q := reachEquiv.apply_symm_apply _
    have residualBefore : reachable_residual_map M recognizes before = q := by
      rw [← equivalent before, sameBefore, Equiv.apply_symm_apply]
    rw [← sameBefore, ← residualBefore]
    exact (reachable_residual_map_accept M recognizes before).symm

/-- Math Workspace anchor: h-d79c8bfc6b757c3c (Any two smallest DFAs differ by a reindexing). -/
theorem smallest_dfas_are_reindexings {τ : Type w} (M : DFA α σ) (N : DFA α τ)
    [Finite σ] [Finite τ] (mLanguage : M.accepts = L) (nLanguage : N.accepts = L)
    (mSmallest : Nat.card σ = Nat.card (Set.range L.leftQuotient))
    (nSmallest : Nat.card τ = Nat.card (Set.range L.leftQuotient)) :
    ∃ e : σ ≃ τ, M.reindex e = N := by
  obtain ⟨eM, eqM⟩ := minimum_dfa_is_residual M mLanguage mSmallest
  obtain ⟨eN, eqN⟩ := minimum_dfa_is_residual N nLanguage nSmallest
  refine ⟨eM.trans eN.symm, ?_⟩
  change DFA.reindex eN.symm (DFA.reindex eM M) = N
  rw [eqM, ← eqN, ← DFA.symm_reindex]
  exact (DFA.reindex eN).symm_apply_apply N

end MathLibrary.MathematicalComputerScience
