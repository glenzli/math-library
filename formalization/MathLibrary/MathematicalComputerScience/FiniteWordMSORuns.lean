import MathLibrary.MathematicalComputerScience.FiniteWordMSOConnectives

/-!
# Expressing a deterministic run in finite-word MSO

One set variable per state marks the positions after whose letters the
machine is in that state. The formula enforces the partition, initial
transition, adjacent transitions, and accepting last state. The empty
word is tested separately using the initial acceptance flag.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.FiniteWordMSO

variable {α : Type*}

private def partitionCheck (m : ℕ) : FiniteWordMSO α 1 m :=
  .and (disjoin ((List.finRange m).map (fun q => .member 0 q)))
    (conjoin ((List.finRange m).map fun q =>
      implies (.member 0 q) (conjoin (((List.finRange m).filter (fun r => decide (r ≠ q))).map
        (fun r => .not (.member 0 r))))))

private noncomputable def initialCheck [Fintype α] {m : ℕ} (M : DFA α (Fin m)) : FiniteWordMSO α 1 m :=
  implies firstPosition (conjoin ((Finset.univ : Finset α).toList.map fun a =>
    implies (.letter a 0) (.member 0 (M.step M.start a))))

private noncomputable def transitionCheck [Fintype α] {m : ℕ} (M : DFA α (Fin m)) : FiniteWordMSO α 2 m :=
  implies nextPositions (conjoin ((List.finRange m).map fun q =>
    conjoin ((Finset.univ : Finset α).toList.map fun a =>
      implies (.and (.member 0 q) (.letter a 1)) (.member 1 (M.step q a)))))

private noncomputable def finalCheck {m : ℕ} (M : DFA α (Fin m)) : FiniteWordMSO α 1 m := by
  classical
  exact implies lastPosition (disjoin (((Finset.univ : Finset (Fin m)).filter (fun q => q ∈ M.accept)).toList.map
    (fun q => .member 0 q)))

private theorem holds_partitionCheck {m : ℕ} (word : List α)
    (p : Fin 1 → Fin word.length) (S : Fin m → Fin word.length → Bool) :
    (partitionCheck m).Holds word p S ↔ ∃! q, S q (p 0) = true := by
  change (disjoin ((List.finRange m).map _)).Holds word p S ∧
    (conjoin ((List.finRange m).map _)).Holds word p S ↔ _
  rw [holds_disjoin_map, holds_conjoin_map]
  simp only [List.mem_finRange, true_and, true_implies, Holds]
  constructor
  · rintro ⟨⟨q, marked⟩, excludes⟩
    refine ⟨q, marked, ?_⟩
    intro r hit
    by_contra different
    have excluded := (holds_implies _ _ word p S).mp (excludes q) marked
    have test := (holds_conjoin_map _ _ word p S).mp excluded r (by simp [different])
    exact test hit
  · rintro ⟨q, marked, unique⟩
    refine ⟨⟨q, marked⟩, ?_⟩
    intro r
    apply (holds_implies _ _ word p S).mpr
    intro hit
    apply (holds_conjoin_map _ _ word p S).mpr
    intro j filtered atJ
    have different : j ≠ r := by simpa using filtered
    exact different ((unique j atJ).trans (unique r hit).symm)

private theorem holds_initialCheck [Fintype α] {m : ℕ} (M : DFA α (Fin m)) (word : List α)
    (p : Fin 1 → Fin word.length) (S : Fin m → Fin word.length → Bool) :
    (initialCheck M).Holds word p S ↔
      (p 0).val = 0 → S (M.step M.start (word.get (p 0))) (p 0) = true := by
  rw [initialCheck, holds_implies, holds_firstPosition]
  constructor
  · intro rules first
    have row := (holds_conjoin_map _ _ word p S).mp (rules first) (word.get (p 0)) (by simp)
    exact (holds_implies _ _ word p S).mp row rfl
  · intro good first
    apply (holds_conjoin_map _ _ word p S).mpr
    intro a _
    apply (holds_implies _ _ word p S).mpr
    intro reads
    change word.get (p 0) = a at reads
    rw [← reads]
    exact good first

private theorem holds_transitionCheck [Fintype α] {m : ℕ} (M : DFA α (Fin m)) (word : List α)
    (p : Fin 2 → Fin word.length) (S : Fin m → Fin word.length → Bool) :
    (transitionCheck M).Holds word p S ↔
      (p 1).val = (p 0).val + 1 → ∀ q, S q (p 0) = true →
        S (M.step q (word.get (p 1))) (p 1) = true := by
  rw [transitionCheck, holds_implies, holds_nextPositions]
  constructor
  · intro rules adjacent q state
    have fromQ := (holds_conjoin_map _ _ word p S).mp (rules adjacent) q (List.mem_finRange q)
    have row := (holds_conjoin_map _ _ word p S).mp fromQ (word.get (p 1)) (by simp)
    exact (holds_implies _ _ word p S).mp row ⟨state, rfl⟩
  · intro next adjacent
    apply (holds_conjoin_map _ _ word p S).mpr
    intro q _
    apply (holds_conjoin_map _ _ word p S).mpr
    intro a _
    apply (holds_implies _ _ word p S).mpr
    rintro ⟨state, reads⟩
    change word.get (p 1) = a at reads
    rw [← reads]
    exact next adjacent q state

private theorem holds_finalCheck {m : ℕ} (M : DFA α (Fin m)) (word : List α)
    (p : Fin 1 → Fin word.length) (S : Fin m → Fin word.length → Bool) :
    (finalCheck M).Holds word p S ↔ (p 0).val + 1 = word.length →
      ∃ q ∈ M.accept, S q (p 0) = true := by
  classical
  rw [finalCheck, holds_implies, holds_lastPosition]
  constructor
  · intro rules last
    obtain ⟨q, accepted, marked⟩ := (holds_disjoin_map _ _ word p S).mp (rules last)
    exact ⟨q, by simpa using accepted, marked⟩
  · intro correct last
    obtain ⟨q, accepted, marked⟩ := correct last
    exact (holds_disjoin_map _ _ word p S).mpr ⟨q, by simpa using accepted, marked⟩

structure RunMarking {m : ℕ} (M : DFA α (Fin m)) (word : List α)
    (S : Fin m → Fin word.length → Bool) : Prop where
  partition : ∀ i, ∃! q, S q i = true
  initial : ∀ i, i.val = 0 → S (M.step M.start (word.get i)) i = true
  transition : ∀ i j, j.val = i.val + 1 → ∀ q, S q i = true →
    S (M.step q (word.get j)) j = true
  final : ∀ i, i.val + 1 = word.length → ∃ q ∈ M.accept, S q i = true

noncomputable def dfa_run_clauses [Fintype α] {m : ℕ} (M : DFA α (Fin m)) : FiniteWordMSO α 0 m :=
  .and (allPositions (partitionCheck m)) (.and (allPositions (initialCheck M))
    (.and (allPositions (allPositions (transitionCheck M))) (allPositions (finalCheck M))))

/-- Math Workspace anchor: h-778d25e9e722d4f8 (The syntactic run clause formula means exactly the specified marker constraints). -/
theorem dfa_run_clauses_correct [Fintype α] {m : ℕ} (M : DFA α (Fin m)) (word : List α)
    (unused : Fin 0 → Fin word.length) (S : Fin m → Fin word.length → Bool) :
    (dfa_run_clauses M).Holds word unused S ↔ RunMarking M word S := by
  change (allPositions (partitionCheck m)).Holds word unused S ∧
    (allPositions (initialCheck M)).Holds word unused S ∧
    (allPositions (allPositions (transitionCheck M))).Holds word unused S ∧
    (allPositions (finalCheck M)).Holds word unused S ↔ _
  have only (i : Fin word.length) : Fin.lastCases i unused (0 : Fin 1) = i := Fin.lastCases_last
  have first (i j : Fin word.length) : Fin.lastCases j (Fin.lastCases i unused) (0 : Fin 2) = i := by
    change Fin.lastCases j (Fin.lastCases i unused) (Fin.castSucc (0 : Fin 1)) = i
    rw [Fin.lastCases_castSucc, only]
  have second (i j : Fin word.length) : Fin.lastCases j (Fin.lastCases i unused) (1 : Fin 2) = j := by
    exact Fin.lastCases_last
  simp only [holds_allPositions, holds_partitionCheck, holds_initialCheck, holds_transitionCheck,
    holds_finalCheck, only, first, second]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.partition, h.initial, h.transition, h.final⟩⟩

private theorem dfa_prefix_last_step {m : ℕ} (M : DFA α (Fin m)) (word : List α) (i : Fin word.length) :
    M.eval (word.take (i.val + 1)) = M.step (M.eval (word.take i.val)) (word.get i) := by
  rw [List.take_succ_eq_append_getElem i.isLt, DFA.eval_append_singleton]
  rfl

theorem run_marking_contains_actual_run {m : ℕ} (M : DFA α (Fin m)) (word : List α)
    (S : Fin m → Fin word.length → Bool) (marked : RunMarking M word S) (i : Fin word.length) :
    S (M.eval (word.take (i.val + 1))) i = true := by
  have exactAt (k : ℕ) (within : k < word.length) :
      S (M.eval (word.take (k + 1))) ⟨k, within⟩ = true := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero =>
        rw [dfa_prefix_last_step M word ⟨0, within⟩]
        exact marked.initial ⟨0, within⟩ rfl
      | succ k =>
        let previous : Fin word.length := ⟨k, by omega⟩
        let current : Fin word.length := ⟨k + 1, within⟩
        have wasMarked := ih k (Nat.lt_succ_self _) previous.isLt
        rw [dfa_prefix_last_step M word current]
        exact marked.transition previous current rfl _ wasMarked
  exact exactAt i.val i.isLt

theorem dfa_run_marking_iff_accepts_nonempty {m : ℕ} (M : DFA α (Fin m))
    (word : List α) (nonempty : word ≠ []) :
    (∃ S : Fin m → Fin word.length → Bool, RunMarking M word S) ↔ word ∈ M.accepts := by
  constructor
  · rintro ⟨S, marking⟩
    have positive : 0 < word.length := List.length_pos_iff.mpr nonempty
    let last : Fin word.length := ⟨word.length - 1, by omega⟩
    have trulyLast : last.val + 1 = word.length := by dsimp [last]; omega
    obtain ⟨q, accepted, state⟩ := marking.final last trulyLast
    have actual := run_marking_contains_actual_run M word S marking last
    rw [trulyLast, List.take_of_length_le (le_refl _)] at actual
    obtain ⟨j, _, unique⟩ := marking.partition last
    have same : M.eval word = q := (unique _ actual).trans (unique q state).symm
    rw [DFA.mem_accepts, same]
    exact accepted
  · intro accepted
    let S (q : Fin m) (i : Fin word.length) := decide (M.eval (word.take (i.val + 1)) = q)
    refine ⟨S, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro i
      exact ⟨M.eval (word.take (i.val + 1)), decide_eq_true rfl,
        fun q actual => (of_decide_eq_true actual).symm⟩
    · intro i first
      unfold S
      apply decide_eq_true
      rw [dfa_prefix_last_step, first]
      rfl
    · intro i j adjacent q state
      have actual := of_decide_eq_true state
      unfold S
      apply decide_eq_true
      rw [dfa_prefix_last_step, adjacent, actual]
    · intro i last
      exact ⟨M.eval word, accepted, by simp [S, last]⟩

noncomputable def finite_dfa_mso_sentence [Fintype α] {m : ℕ} (M : DFA α (Fin m)) : FiniteWordMSO α 0 0 := by
  classical
  exact .or (if M.start ∈ M.accept then noPosition else .not .truth)
    (.and (.not noPosition) (existsAllSets (dfa_run_clauses M)))

theorem finite_dfa_mso_sentence_correct [Fintype α] {m : ℕ} (M : DFA α (Fin m)) (word : List α)
    (p : Fin 0 → Fin word.length) (S : Fin 0 → Fin word.length → Bool) :
    (finite_dfa_mso_sentence M).Holds word p S ↔ word ∈ M.accepts := by
  classical
  have emptyBranch :
      (if M.start ∈ M.accept then noPosition else .not .truth : FiniteWordMSO α 0 0).Holds word p S ↔
      word = [] ∧ M.start ∈ M.accept := by
    by_cases initial : M.start ∈ M.accept <;> simp [initial, holds_noPosition, Holds]
  change ((if M.start ∈ M.accept then noPosition else .not .truth : FiniteWordMSO α 0 0).Holds word p S ∨
    (¬ (noPosition : FiniteWordMSO α 0 0).Holds word p S ∧
      (existsAllSets (dfa_run_clauses M)).Holds word p S)) ↔ _
  rw [emptyBranch, holds_noPosition, holds_existsAllSets]
  simp only [dfa_run_clauses_correct]
  by_cases empty : word = []
  · subst word
    simp [DFA.mem_accepts]
  · rw [and_iff_right empty, dfa_run_marking_iff_accepts_nonempty M word empty]
    simp [empty]

/-- Math Workspace anchor: h-778d25e9e722d4f8 (Every regular language is defined by a genuine closed finite-word sentence). -/
theorem regular_language_has_closed_mso [Fintype α] {L : Language α} (regular : L.IsRegular) :
    ∃ sentence : FiniteWordMSO α 0 0, ∀ word : List α,
      sentence.Holds word (fun i => i.elim0) (fun i => i.elim0) ↔ word ∈ L := by
  obtain ⟨σ, finite, M, recognizes⟩ := regular
  letI := finite
  let indexed := M.reindex (Fintype.equivFin σ)
  have same : indexed.accepts = L := (DFA.accepts_reindex M _).trans recognizes
  exact ⟨finite_dfa_mso_sentence indexed, fun word => by
    rw [finite_dfa_mso_sentence_correct, same]⟩

end MathLibrary.MathematicalComputerScience.FiniteWordMSO
