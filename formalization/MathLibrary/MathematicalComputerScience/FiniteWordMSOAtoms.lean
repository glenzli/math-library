import MathLibrary.MathematicalComputerScience.FiniteWordMarkedValuations

/-!
# The finite automata for atomic marked-word tests

Equality, the letter predicate, and membership ask for a local condition at
each position. Strict order checks which of the two marks is encountered
first, and rejects when the first marks are simultaneous.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

def letterwise_test_dfa {α : Type*} (test : α → Bool) : DFA α Bool where
  start := true
  step := fun good letter => good && test letter
  accept := {true}

def letterwise_test_language {α : Type*} (test : α → Bool) : Language α :=
  {word | word.all test = true}

theorem letterwise_test_accepts {α : Type*} (test : α → Bool) :
    (letterwise_test_dfa test).accepts = letterwise_test_language test := by
  have reads (word : List α) : (letterwise_test_dfa test).eval word = word.all test := by
    induction word using List.reverseRecOn with
    | nil => rfl
    | append_singleton word a ih =>
      rw [DFA.eval_append_singleton, List.all_append]
      change ((letterwise_test_dfa test).eval word && test a) = _
      rw [ih]
      simp
  ext word
  change (letterwise_test_dfa test).eval word = true ↔ word.all test = true
  rw [reads]

theorem letterwise_test_isRegular {α : Type*} (test : α → Bool) : (letterwise_test_language test).IsRegular :=
  ⟨Bool, inferInstance, letterwise_test_dfa test, letterwise_test_accepts test⟩

inductive FirstMarkState
  | waiting
  | leftFirst
  | rightOrBoth
  deriving DecidableEq, Fintype

def first_mark_dfa {α : Type*} (left right : α → Bool) : DFA α FirstMarkState where
  start := .waiting
  step
  | .waiting, a => if right a then .rightOrBoth else if left a then .leftFirst else .waiting
  | .leftFirst, _ => .leftFirst
  | .rightOrBoth, _ => .rightOrBoth
  accept := {.leftFirst}

def first_mark_order_language {α : Type*} (left right : α → Bool) : Language α :=
  {word | word.findIdx left < word.findIdx right}

private theorem first_mark_dfa_absorbs {α : Type*} (left right : α → Bool)
    (word : List α) :
    (first_mark_dfa left right).evalFrom .leftFirst word = .leftFirst ∧
      (first_mark_dfa left right).evalFrom .rightOrBoth word = .rightOrBoth := by
  induction word with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ih

/-- Math Workspace anchor: h-2bdb2baa0af13df5 (The first-mark DFA checks strict order). -/
theorem first_mark_order_accepts {α : Type*} (left right : α → Bool) :
    (first_mark_dfa left right).accepts = first_mark_order_language left right := by
  ext word
  change (first_mark_dfa left right).evalFrom .waiting word = .leftFirst ↔ word.findIdx left < word.findIdx right
  induction word with
  | nil =>
    exact iff_of_false (fun h => FirstMarkState.noConfusion h) (Nat.lt_irrefl 0)
  | cons a word ih =>
    rw [DFA.evalFrom_cons, List.findIdx_cons, List.findIdx_cons]
    change (first_mark_dfa left right).evalFrom
      (if right a then .rightOrBoth else if left a then .leftFirst else .waiting) word = .leftFirst ↔ _
    cases r : right a
    · cases l : left a
      · simpa [r, l] using ih
      · simp [(first_mark_dfa_absorbs left right word).1]
    · simp [(first_mark_dfa_absorbs left right word).2]

theorem first_mark_order_isRegular {α : Type*} (left right : α → Bool) :
    (first_mark_order_language left right).IsRegular :=
  ⟨FirstMarkState, inferInstance, first_mark_dfa left right, first_mark_order_accepts left right⟩

theorem letterwise_test_on_encoding {α : Type*} {r s : ℕ}
    (test : MSOMarkedLetter α r s → Bool) (word : List α)
    (p : Fin r → Fin word.length) (S : Fin s → Fin word.length → Bool) :
    encode_mso_valuation word p S ∈ letterwise_test_language test ↔
      ∀ i : Fin word.length, test (word.get i, fun x => decide (i = p x), fun y => S y i) = true := by
  change (encode_mso_valuation word p S).all test = true ↔ _
  rw [List.all_eq_true]
  unfold encode_mso_valuation
  constructor
  · intro checks i
    exact checks _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro checks a member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact checks i

theorem first_position_mark_on_encoding {α : Type*} {r s : ℕ} (word : List α)
    (p : Fin r → Fin word.length) (S : Fin s → Fin word.length → Bool) (x : Fin r) :
    (encode_mso_valuation word p S).findIdx (fun a => a.2.1 x) = (p x).val := by
  have within : (p x).val < (encode_mso_valuation word p S).length := by
    simp [encode_mso_valuation]
  apply (List.findIdx_eq within).mpr
  constructor
  · simp [encode_mso_valuation]
  · intro j earlier
    simp only [encode_mso_valuation, List.getElem_ofFn, decide_eq_false_iff_not]
    exact fun equality => Nat.ne_of_lt earlier (congrArg Fin.val equality)

end MathLibrary.MathematicalComputerScience
