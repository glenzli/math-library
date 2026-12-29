import MathLibrary.MathematicalComputerScience.FiniteWordMSORuns

/-!
# Two closed finite-word sentences

An alternating set marks exactly the even positions. Requiring the first
position and forbidding the last gives parity of the length, with a separate
empty-word branch. The two-state final-letter example uses the same run
formula as the general DFA construction.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

open FiniteWordMSO

def even_length_marker_body (α : Type*) : FiniteWordMSO α 0 1 :=
  .and (allPositions (implies firstPosition (.member 0 0)))
    (.and (allPositions (implies lastPosition (.not (.member 0 0))))
      (allPositions (allPositions (implies nextPositions
        (biconditional (.member 0 0) (.not (.member 1 0)))))))

def even_length_mso_sentence (α : Type*) : FiniteWordMSO α 0 0 :=
  .or noPosition (.and (.not noPosition) (.existsSet (even_length_marker_body α)))

theorem even_length_marker_body_iff {α : Type*} (word : List α)
    (p : Fin 0 → Fin word.length) (S : Fin 1 → Fin word.length → Bool) :
    (even_length_marker_body α).Holds word p S ↔
    (∀ i : Fin word.length, i.val = 0 → S 0 i = true) ∧
    (∀ i : Fin word.length, i.val + 1 = word.length → S 0 i ≠ true) ∧
      ∀ i j : Fin word.length, j.val = i.val + 1 → (S 0 i = true ↔ S 0 j ≠ true) := by
  have only (i : Fin word.length) : Fin.lastCases i p (0 : Fin 1) = i := Fin.lastCases_last
  have first (i j : Fin word.length) : Fin.lastCases j (Fin.lastCases i p) (0 : Fin 2) = i := by
    change Fin.lastCases j (Fin.lastCases i p) (Fin.castSucc (0 : Fin 1)) = i
    rw [Fin.lastCases_castSucc, only]
  have second (i j : Fin word.length) : Fin.lastCases j (Fin.lastCases i p) (1 : Fin 2) = j :=
    Fin.lastCases_last
  simp only [even_length_marker_body, Holds, holds_allPositions, holds_implies, holds_biconditional,
    holds_firstPosition, holds_lastPosition, holds_nextPositions, only, first, second]

theorem alternating_marks_select_even_positions {n : ℕ} (marks : Fin n → Bool)
    (initial : ∀ i, i.val = 0 → marks i = true)
    (alternates : ∀ i j, j.val = i.val + 1 → (marks i = true ↔ marks j ≠ true))
    (i : Fin n) : marks i = true ↔ i.val % 2 = 0 := by
  have position (j : ℕ) (bound : j < n) : marks ⟨j, bound⟩ = true ↔ j % 2 = 0 := by
    induction j with
    | zero => exact iff_of_true (initial ⟨0, bound⟩ rfl) rfl
    | succ j ih =>
      let previous : Fin n := ⟨j, by omega⟩
      let current : Fin n := ⟨j + 1, bound⟩
      have adjacent := alternates previous current rfl
      have flipped : marks current = true ↔ marks previous ≠ true := by
        constructor
        · exact fun now last => adjacent.mp last now
        · intro last
          by_contra notNow
          exact last (adjacent.mpr notNow)
      change marks current = true ↔ (j + 1) % 2 = 0
      have lastParity : marks previous = true ↔ j % 2 = 0 := ih previous.isLt
      rw [flipped, ne_eq, lastParity]
      omega
  exact position i.val i.isLt

/-- Math Workspace anchor: h-ad375182bd4489c1 (The alternating-set sentence defines even lengths). -/
theorem even_length_mso_sentence_iff {α : Type*} (word : List α)
    (p : Fin 0 → Fin word.length) (S : Fin 0 → Fin word.length → Bool) :
    (even_length_mso_sentence α).Holds word p S ↔ word.length % 2 = 0 := by
  change (noPosition : FiniteWordMSO α 0 0).Holds word p S ∨
    (¬ (noPosition : FiniteWordMSO α 0 0).Holds word p S ∧
      ∃ U : Fin word.length → Bool, (even_length_marker_body α).Holds word p (Fin.lastCases U S)) ↔ _
  rw [holds_noPosition]
  constructor
  · rintro (rfl | ⟨nonempty, U, body⟩)
    · rfl
    · have positive := List.length_pos_iff.mpr nonempty
      obtain ⟨initial, final, alternating⟩ := (even_length_marker_body_iff _ _ _).mp body
      let last : Fin word.length := ⟨word.length - 1, by omega⟩
      have lastAtEnd : last.val + 1 = word.length := by dsimp [last]; omega
      have oddLast : last.val % 2 ≠ 0 :=
        fun even => final last lastAtEnd ((alternating_marks_select_even_positions _ initial alternating last).mpr even)
      omega
  · intro even
    by_cases empty : word = []
    · exact Or.inl empty
    · refine Or.inr ⟨empty, fun i => decide (i.val % 2 = 0), (even_length_marker_body_iff _ _ _).mpr ?_⟩
      have lastChoice : Fin.lastCases (motive := fun _ : Fin 1 => Fin word.length → Bool)
          (fun j => decide (j.val % 2 = 0)) S 0 = (fun j => decide (j.val % 2 = 0)) := Fin.lastCases_last
      have lastCol (i : Fin word.length) :
          Fin.lastCases (motive := fun _ : Fin 1 => Fin word.length → Bool)
            (fun j => decide (j.val % 2 = 0)) S 0 i = decide (i.val % 2 = 0) := congrFun lastChoice i
      refine ⟨?_, ?_, ?_⟩
      · intro i first
        rw [lastCol, first]
        decide
      · intro i last
        rw [lastCol, ne_eq, decide_eq_true_eq]
        omega
      · intro i j adjacent
        rw [lastCol i, lastCol j, ne_eq, decide_eq_true_eq, decide_eq_true_eq]
        omega

def final_b_machine : DFA Bool (Fin 2) where
  start := 0
  step := fun _ a => if a then 1 else 0
  accept := {1}

/-- Math Workspace anchor: h-d469f156c405cda3 (The concrete last-letter DFA has exactly these run clauses). -/
theorem final_b_marking_conditions (word : List Bool) (S : Fin 2 → Fin word.length → Bool) :
    RunMarking final_b_machine word S ↔
    (∀ i, ∃! q, S q i = true) ∧
    (∀ i, i.val = 0 → S (if word.get i then 1 else 0) i = true) ∧
    (∀ i j, j.val = i.val + 1 → ∀ q, S q i = true → S (if word.get j then 1 else 0) j = true) ∧
    (∀ i, i.val + 1 = word.length → S 1 i = true) := by
  constructor
  · intro valid
    refine ⟨valid.partition, valid.initial, valid.transition, ?_⟩
    intro i last
    obtain ⟨q, accepted, marked⟩ := valid.final i last
    change q = 1 at accepted
    rwa [accepted] at marked
  · rintro ⟨partition, initial, transition, final⟩
    exact ⟨partition, initial, transition, fun i last => ⟨1, rfl, final i last⟩⟩

theorem final_b_sentence_accepts_last_b (word : List Bool) :
    (finite_dfa_mso_sentence final_b_machine).Holds word (fun i => i.elim0) (fun i => i.elim0) ↔
      ∃ before, word = before ++ [true] := by
  rw [finite_dfa_mso_sentence_correct]
  cases word using List.reverseRecOn with
  | nil =>
    change (0 : Fin 2) = 1 ↔ ∃ before, [] = before ++ [true]
    simp
  | append_singleton word a =>
    rw [DFA.mem_accepts, DFA.eval_append_singleton]
    change (if a then (1 : Fin 2) else 0) = 1 ↔ ∃ before, word ++ [a] = before ++ [true]
    cases a
    · constructor
      · intro impossible
        exact (by decide : (0 : Fin 2) ≠ 1) impossible |>.elim
      · rintro ⟨before, same⟩
        have final := congrArg List.getLast? same
        simp at final
    · exact iff_of_true rfl ⟨word, rfl⟩

/-- Math Workspace anchor: h-d469f156c405cda3 (The concrete last-letter sentence rejects the empty word). -/
theorem final_b_sentence_rejects_empty :
    ¬ (finite_dfa_mso_sentence final_b_machine).Holds [] (fun i => i.elim0) (fun i => i.elim0) := by
  rw [finite_dfa_mso_sentence_correct]
  change (0 : Fin 2) ≠ 1
  decide

end MathLibrary.MathematicalComputerScience
