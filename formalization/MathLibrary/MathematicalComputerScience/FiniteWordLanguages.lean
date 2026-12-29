import MathLibrary.MathematicalComputerScience.PartialDFACompletion
import Mathlib.Data.List.Basic

/-!
# Singleton word languages and infinite Boolean operations

A singleton language uses a prefix-length state and a rejecting sink. The
union of the balanced binary block singletons needs infinitely many
different prefix behaviors.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

/-- While matching a fixed word, advance only if the next letter agrees. -/
def exact_word_step {α : Type*} [DecidableEq α] (target : List α)
    (q : Fin (target.length + 1)) (a : α) : Option (Fin (target.length + 1)) :=
  if inRange : q.val < target.length then
    if a = target[q.val] then some ⟨q.val + 1, Nat.succ_lt_succ inRange⟩ else none
  else none

/-- The states count the matched prefix length, or record failure. -/
def exact_word_dfa {α : Type*} [DecidableEq α] (target : List α) :
    DFA α (Option (Fin (target.length + 1))) :=
  partial_completion (exact_word_step target) 0 {Fin.last target.length}

theorem exact_word_partial_run {α : Type*} [DecidableEq α] (target word : List α)
    (q r : Fin (target.length + 1)) :
    partial_run (exact_word_step target) q word = some r ↔
      word <+: target.drop q.val ∧ r.val = q.val + word.length := by
  induction word generalizing q with
  | nil =>
    simp [partial_run, Fin.ext_iff, eq_comm]
  | cons a word ih =>
    by_cases inRange : q.val < target.length
    · rw [partial_run, exact_word_step, dif_pos inRange,
        List.drop_eq_getElem_cons inRange, List.cons_prefix_cons]
      by_cases letterMatch : a = target[q.val]
      · simp only [letterMatch, if_true, Option.bind_some, ih, List.length_cons, true_and]
        constructor <;> rintro ⟨matchingPrefix, length⟩ <;> exact ⟨matchingPrefix, by omega⟩
      · simp [letterMatch]
    · have exhausted : target.drop q.val = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_gt inRange)
      simp [partial_run, exact_word_step, inRange, exhausted]

theorem exact_word_dfa_accepts {α : Type*} [DecidableEq α] (target : List α) :
    (exact_word_dfa target).accepts = {target} := by
  rw [exact_word_dfa, partial_completion_accepts]
  ext word
  change (∃ q, partial_run (exact_word_step target) 0 word = some q ∧
      q = Fin.last target.length) ↔ word = target
  constructor
  · rintro ⟨q, reads, rfl⟩
    obtain ⟨matchingPrefix, length⟩ := (exact_word_partial_run target word 0 (Fin.last target.length)).mp reads
    exact (by simpa using matchingPrefix : word <+: target).eq_of_length (by simpa using length.symm)
  · intro same
    subst word
    exact ⟨Fin.last target.length,
      (exact_word_partial_run target target 0 (Fin.last target.length)).mpr (by simp), rfl⟩

/-- A block of zeros followed by a block of ones of the same length. -/
def equal_binary_blocks : Language Bool :=
  {word | ∃ n : ℕ, word = List.replicate n false ++ List.replicate n true}

theorem binary_block_mem_equal_iff (i j : ℕ) :
    List.replicate i false ++ List.replicate j true ∈ equal_binary_blocks ↔ i = j := by
  constructor
  · rintro ⟨n, equal⟩
    have zeros := congrArg (List.count false) equal
    have ones := congrArg (List.count true) equal
    simp [List.count_replicate] at zeros ones
    exact zeros.trans ones.symm
  · rintro rfl
    exact ⟨i, rfl⟩

theorem equal_binary_blocks_not_regular : ¬ equal_binary_blocks.IsRegular := by
  intro regular
  obtain ⟨σ, finite, machine, recognizes⟩ := regular
  letI := finite
  let prefixStates (i : Fin (Fintype.card σ + 1)) := machine.eval (List.replicate i.val false)
  obtain ⟨i, j, distinct, same⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt prefixStates (by simp)
  have firstAccepted : List.replicate i.val false ++ List.replicate i.val true ∈ machine.accepts := by
    rw [recognizes]
    exact (binary_block_mem_equal_iff _ _).mpr rfl
  have sameAfterSuffix :
      machine.eval (List.replicate i.val false ++ List.replicate i.val true) =
      machine.eval (List.replicate j.val false ++ List.replicate i.val true) := by
    change machine.evalFrom machine.start (_ ++ _) = machine.evalFrom machine.start (_ ++ _)
    rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
    change machine.evalFrom (prefixStates i) _ = machine.evalFrom (prefixStates j) _
    rw [same]
  have secondAccepted : List.replicate j.val false ++ List.replicate i.val true ∈ machine.accepts := by
    change machine.eval (List.replicate j.val false ++ List.replicate i.val true) ∈ machine.accept
    rw [← sameAfterSuffix]
    exact firstAccepted
  rw [recognizes] at secondAccepted
  exact distinct (Fin.ext ((binary_block_mem_equal_iff j.val i.val).mp secondAccepted).symm)

/-- Math Workspace anchor: h-44278532bd2a89cd ( regular languages infinite union and intersection counterexample ). -/
theorem regular_languages_infinite_union_and_intersection_counterexample :
    let singles (n : ℕ) : Language Bool := {List.replicate n false ++ List.replicate n true}
    (∀ n, (singles n).IsRegular) ∧
      ¬ Language.IsRegular (⋃ n, (singles n : Set (List Bool))) ∧
      (∀ n, (singles n)ᶜ.IsRegular) ∧
      ¬ Language.IsRegular (⋂ n, ((singles n)ᶜ : Set (List Bool))) := by
  let singles (n : ℕ) : Language Bool := {List.replicate n false ++ List.replicate n true}
  change (∀ n, (singles n).IsRegular) ∧
      ¬ Language.IsRegular (⋃ n, (singles n : Set (List Bool))) ∧
      (∀ n, (singles n)ᶜ.IsRegular) ∧
      ¬ Language.IsRegular (⋂ n, ((singles n)ᶜ : Set (List Bool)))
  have regularSingletons (n : ℕ) : (singles n).IsRegular :=
    ⟨_, inferInstance, exact_word_dfa _, exact_word_dfa_accepts _⟩
  have unionIsBalanced : (⋃ n, (singles n : Set (List Bool))) = (equal_binary_blocks : Set (List Bool)) := by
    ext word
    rw [Set.mem_iUnion]
    rfl
  have interIsComplement :
      (⋂ n, ((singles n)ᶜ : Set (List Bool))) = (equal_binary_blocksᶜ : Language Bool) := by
    ext word
    rw [Set.mem_iInter]
    change (∀ n : ℕ, word ≠ List.replicate n false ++ List.replicate n true) ↔
      ¬ ∃ n : ℕ, word = List.replicate n false ++ List.replicate n true
    simp
  refine ⟨regularSingletons, ?_, fun n => (regularSingletons n).compl, ?_⟩
  · rw [unionIsBalanced]
    exact equal_binary_blocks_not_regular
  · rw [interIsComplement, Language.IsRegular_compl]
    exact equal_binary_blocks_not_regular

end MathLibrary.MathematicalComputerScience
