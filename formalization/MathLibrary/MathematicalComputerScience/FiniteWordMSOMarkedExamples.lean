import MathLibrary.MathematicalComputerScience.FiniteWordMSOConnectives

/-!
# Empty words, strict order, and relative complement

An empty word has no position value but has one set value. The marked-word
DFA for finding a later letter begins its search after the marked position.
Complementing a formula preserves marker legality.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

open FiniteWordMSO

def exists_position_sentence : FiniteWordMSO Unit 0 0 := .existsPosition (.same 0 0)

def exists_set_tautology_sentence : FiniteWordMSO Unit 0 0 :=
  .existsSet (allPositions (.or (.member 0 0) (.not (.member 0 0))))

/-- Math Workspace anchor: h-b9cf079d469cdfde (The empty word distinguishes position and set quantification). -/
theorem empty_word_position_and_set_quantifiers :
    (¬ exists_position_sentence.Holds [] (fun i => i.elim0) (fun i => i.elim0)) ∧
    exists_set_tautology_sentence.Holds [] (fun i => i.elim0) (fun i => i.elim0) ∧
    ([] : List (MSOMarkedLetter Unit 0 1)) ∈ valid_marked_words Unit 0 1 ∧
    ([] : List (MSOMarkedLetter Unit 1 0)) ∉ valid_marked_words Unit 1 0 := by
  refine ⟨?_, ?_, fun x => x.elim0, ?_⟩
  · rintro ⟨i, _⟩
    exact i.elim0
  · refine ⟨fun i => i.elim0, (holds_allPositions _ _ _ _).mpr (fun i => i.elim0)⟩
  · intro valid
    have impossible := valid 0
    cases impossible

theorem empty_word_only_set_encoding (marked : List (MSOMarkedLetter Unit 0 1))
    (underlying : marked.map Prod.fst = []) : marked = [] :=
  List.map_eq_nil_iff.mp underlying

inductive AfterMarkState
  | beforeMark
  | afterMark
  | foundB
  deriving DecidableEq, Fintype

def later_b_dfa : DFA (MSOMarkedLetter Bool 1 0) AfterMarkState where
  start := .beforeMark
  step
  | .beforeMark, a => if a.2.1 0 then .afterMark else .beforeMark
  | .afterMark, a => if a.1 then .foundB else .afterMark
  | .foundB, _ => .foundB
  accept := {.foundB}

def later_b_formula : FiniteWordMSO Bool 1 0 :=
  .existsPosition (.and (.before 0 1) (.letter true 1))

private theorem later_b_found_absorbs (word : List (MSOMarkedLetter Bool 1 0)) :
    later_b_dfa.evalFrom .foundB word = .foundB := by
  induction word with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem later_b_eval_after (word : List (MSOMarkedLetter Bool 1 0)) :
    later_b_dfa.evalFrom .afterMark word = .foundB ↔ true ∈ word.map Prod.fst := by
  induction word with
  | nil =>
    exact iff_of_false (fun h => AfterMarkState.noConfusion h) (by simp)
  | cons a word ih =>
    rw [DFA.evalFrom_cons, List.map_cons, List.mem_cons]
    change later_b_dfa.evalFrom (if a.1 then .foundB else .afterMark) word = .foundB ↔ _
    by_cases b : a.1 = true
    · simp [b, later_b_found_absorbs]
    · simp only [if_neg b, ih]
      exact (or_iff_right (fun h => b h.symm)).symm

theorem later_b_dfa_accepts (word : List (MSOMarkedLetter Bool 1 0)) :
    word ∈ later_b_dfa.accepts ↔ true ∈ (word.drop (word.findIdx (fun a => a.2.1 0) + 1)).map Prod.fst := by
  change later_b_dfa.evalFrom .beforeMark word = .foundB ↔ _
  induction word with
  | nil =>
    exact iff_of_false (fun h => AfterMarkState.noConfusion h) (by simp)
  | cons a word ih =>
    rw [DFA.evalFrom_cons, List.findIdx_cons]
    change later_b_dfa.evalFrom (if a.2.1 0 then .afterMark else .beforeMark) word = .foundB ↔ _
    by_cases mark : a.2.1 0 = true
    · simp [mark, later_b_eval_after]
    · simpa [mark] using ih

private theorem get_b_after_position (word : List Bool) (p : Fin word.length) :
    true ∈ word.drop (p.val + 1) ↔ ∃ j : Fin word.length, p < j ∧ word.get j = true := by
  constructor
  · intro found
    obtain ⟨k, bound, letter⟩ := List.mem_iff_getElem.mp found
    have within : p.val + 1 + k < word.length := by
      rw [List.length_drop] at bound
      omega
    refine ⟨⟨p.val + 1 + k, within⟩, by change p.val < p.val + 1 + k; omega, ?_⟩
    rwa [List.getElem_drop] at letter
  · rintro ⟨j, after, reads⟩
    change p.val < j.val at after
    have within : j.val - (p.val + 1) < (word.drop (p.val + 1)).length := by
      rw [List.length_drop]
      have bound := j.isLt
      omega
    refine List.mem_iff_getElem.mpr ⟨j.val - (p.val + 1), within, ?_⟩
    rw [List.getElem_drop]
    have index : p.val + 1 + (j.val - (p.val + 1)) = j.val := by omega
    simpa [index] using reads

theorem later_b_accepts_encoded_iff (word : List Bool) (p : Fin 1 → Fin word.length)
    (S : Fin 0 → Fin word.length → Bool) :
    encode_mso_valuation word p S ∈ later_b_dfa.accepts ↔ later_b_formula.Holds word p S := by
  rw [later_b_dfa_accepts, first_position_mark_on_encoding, List.map_drop, encode_mso_plain_word]
  change true ∈ word.drop ((p 0).val + 1) ↔ ∃ j : Fin word.length, p 0 < j ∧ word.get j = true
  exact get_b_after_position word (p 0)

/-- Math Workspace anchor: h-81801ea17bea0d72 (The actual DFA on legal markings recognizes a strictly later letter). -/
theorem later_b_legal_language :
    later_b_dfa.accepts ⊓ valid_marked_words Bool 1 0 = later_b_formula.markedLanguage := by
  ext marked
  constructor
  · rintro ⟨accepted, valid⟩
    obtain ⟨p, S, encoded⟩ := valid_marked_is_encoding marked valid
    have acceptedEncoding : encode_mso_valuation (marked.map Prod.fst) p S ∈ later_b_dfa.accepts := by
      rwa [encoded]
    have semantic := (later_b_accepts_encoded_iff _ _ _).mp acceptedEncoding
    have logical := (encoding_accepts_iff later_b_formula _ _ _).mpr semantic
    rwa [encoded] at logical
  · intro logical
    have legal := later_b_formula.markedLanguage_valid marked logical
    obtain ⟨p, S, encoded⟩ := valid_marked_is_encoding marked legal
    have logicalEncoding : encode_mso_valuation (marked.map Prod.fst) p S ∈ later_b_formula.markedLanguage := by
      rwa [encoded]
    have semantic := (encoding_accepts_iff later_b_formula _ _ _).mp logicalEncoding
    have accepts := (later_b_accepts_encoded_iff _ _ _).mpr semantic
    rw [encoded] at accepts
    exact ⟨accepts, legal⟩

def two_row_illegal_valuation : List (MSOMarkedLetter Bool 2 0) :=
  [(false, fun i => decide (i = 1), fun y => y.elim0), (false, fun _ => false, fun y => y.elim0)]

/-- Math Workspace anchor: h-a03fbef867c86b47 (Only the absolute complement contains the concrete illegal encoding). -/
theorem equality_relative_complement_excludes_illegal :
    let equality : FiniteWordMSO Bool 2 0 := .same 0 1
    two_row_illegal_valuation ∈ equality.markedLanguageᶜ ∧
      two_row_illegal_valuation ∉ equality.not.markedLanguage := by
  have illegal : two_row_illegal_valuation ∉ valid_marked_words Bool 2 0 := by
    intro legal
    have count := legal (0 : Fin 2)
    change (0 : ℕ) = 1 at count
    cases count
  dsimp only
  exact ⟨fun same => illegal ((FiniteWordMSO.same (0 : Fin 2) 1).markedLanguage_valid _ same),
    fun negated => illegal ((FiniteWordMSO.not (FiniteWordMSO.same (0 : Fin 2) 1)).markedLanguage_valid _ negated)⟩

end MathLibrary.MathematicalComputerScience
