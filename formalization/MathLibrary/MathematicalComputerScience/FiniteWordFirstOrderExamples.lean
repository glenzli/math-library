import MathLibrary.MathematicalComputerScience.FiniteWordFirstOrder

/-!
# Finite-word games and explicit first-order formulas

The two-block example records the matched offsets. The language examples
use genuine formulas, including vacuous truth on the empty word and the
failure of rank-bounded formulas to count b modulo two.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.FiniteWordFO

open WordEF

/-- Math Workspace anchor: h-4f4bdf52befa263c (short orders two rounds). -/
theorem short_orders_two_rounds :
    Wins 2 (empty (A := finiteOrder 3) (B := finiteOrder 4)) := by
  apply long_orders_win
  exact Or.inr ⟨by decide, by decide⟩

/-- Math Workspace anchor: h-4f4bdf52befa263c (rightmost order response). -/
theorem rightmost_order_response :
    Wins 1 (withPair (empty (A := finiteOrder 3) (B := finiteOrder 4)) (2 : Fin 3) (3 : Fin 4)) := by
  apply split_order_answer
  · exact long_orders_win 1 (Or.inr ⟨by decide, by decide⟩)
  · exact long_orders_win 1 (Or.inl rfl)

/-- Math Workspace anchor: h-a33847fca0d64880 (fixed ab blocks two rounds). -/
theorem fixed_ab_blocks_two_rounds (sentence : Formula Bool 0) (rank : sentence.rank ≤ 2) :
    [true] ++ word_power [false, true] 3 ++ [false] ∈ sentenceLanguage sentence ↔
      [true] ++ word_power [false, true] 4 ++ [false] ∈ sentenceLanguage sentence :=
  repeated_words_agree_on_sentences 2 3 [true] [false, true] [false] (by decide) sentence rank

theorem fixed_ab_blocks_different_lengths :
    ([true] ++ word_power [false, true] 3 ++ [false]).length = 8 ∧
    ([true] ++ word_power [false, true] 4 ++ [false]).length = 10 := by decide

/-- Math Workspace anchor: h-a33847fca0d64880 (second mark in same ab block). -/
theorem second_mark_in_same_ab_block {r : ℕ} {R : Pairing (finiteOrder 3) (finiteOrder 4)}
    (game : Wins r R) {i : Fin 3} {j j' : Fin 4} (first : R i j) (second : R i j') :
    j = j' ∧
      ((finiteOrder 4).copies (wordPositions [false, true])).before
        (j, (0 : Fin 2)) (j', (1 : Fin 2)) := by
  have same := (game.agrees.equal first second).mp rfl
  have earlier : (0 : Fin 2) < 1 := by decide
  exact ⟨same, Or.inr ⟨same, earlier⟩⟩

/-- Math Workspace anchor: h-5c89d3573a0f03e1 (unary even not first order). -/
theorem unary_even_not_first_order (sentence : Formula Unit 0) :
    sentenceLanguage sentence ≠ unary_even_dfa.accepts := by
  intro defines
  let m := threshold sentence.rank
  have agreement := repeated_words_agree_on_sentences sentence.rank m [] [()] [] le_rfl sentence le_rfl
  rw [defines] at agreement
  simp only [List.nil_append, List.append_nil, unary_even_dfa_accepts,
    length_word_power, List.length_singleton, Nat.mul_one] at agreement
  omega

def even_b_language : Language Bool := {word | word.count true % 2 = 0}

theorem repeated_b_count (m : ℕ) :
    (word_power [true] m).count true = m := by
  change (word_power (List.replicate 1 true) m).count true = m
  rw [word_power_replicate, Nat.mul_one, List.count_replicate_self]

/-- Math Workspace anchor: h-01547d765318a159 (first order cannot count even b). -/
theorem first_order_cannot_count_even_b (sentence : Formula Bool 0) :
    sentenceLanguage sentence ≠ even_b_language := by
  intro defines
  let m := threshold sentence.rank
  have agreement := repeated_words_agree_on_sentences sentence.rank m [] [true] [] le_rfl sentence le_rfl
  rw [defines] at agreement
  simp only [List.nil_append, List.append_nil] at agreement
  change (word_power [true] m).count true % 2 = 0 ↔ (word_power [true] (m + 1)).count true % 2 = 0 at agreement
  rw [repeated_b_count, repeated_b_count] at agreement
  omega

def finalLetter {α : Type} (a : α) : Formula α 0 :=
  .existsPoint (.conj (.letter a 0) (Formula.forallPoint (.neg (.before 0 1))))

theorem finalLetter_rank (a : Bool) : (finalLetter a).rank = 2 := rfl

/-- Math Workspace anchor: h-fdd6c38dffc83ad1 (finalLetter holds). -/
theorem finalLetter_holds {α : Type} (a : α) (word : List α) :
    word ∈ sentenceLanguage (finalLetter a) ↔ ∃ prefixWord, word = prefixWord ++ [a] := by
  change (∃ i : Fin word.length, word.get i = a ∧
    (Formula.forallPoint (.neg (.before 0 1))).Holds (wordPositions word)
      (Fin.lastCases i (fun j => j.elim0))) ↔ _
  have lastCondition (i : Fin word.length) :
      (Formula.forallPoint (.neg (.before 0 1))).Holds (wordPositions word)
        (Fin.lastCases i (fun j => j.elim0)) ↔ ∀ j : Fin word.length, ¬ i < j := by
    rw [Formula.holds_forallPoint]
    rfl
  simp only [lastCondition]
  cases word using List.reverseRecOn with
  | nil =>
    refine ⟨fun ⟨i, _⟩ => i.elim0, ?_⟩
    rintro ⟨prefixWord, same⟩
    have length := congrArg List.length same
    simp at length
  | append_singleton prefixWord letter =>
    let last : Fin (prefixWord ++ [letter]).length :=
      ⟨prefixWord.length, by simp [List.length_append]⟩
    have lastRead : (prefixWord ++ [letter]).get last = letter := by
      change (prefixWord ++ [letter])[prefixWord.length] = letter
      rw [List.getElem_append_right le_rfl]
      simp
    constructor
    · rintro ⟨i, symbol, maximal⟩
      have atLast : i = last := Fin.ext (by
        change i.val = prefixWord.length
        have bound : i.val < prefixWord.length + 1 := by
          simpa only [List.length_append, List.length_singleton] using i.isLt
        have above := maximal last
        change ¬ i.val < prefixWord.length at above
        omega)
      rw [atLast, lastRead] at symbol
      exact ⟨prefixWord, by rw [symbol]⟩
    · rintro ⟨other, equality⟩
      have symbol : letter = a := by simpa using congrArg List.getLast? equality
      exact ⟨last, lastRead.trans symbol, fun j above => by
        have bound := j.isLt
        simp only [List.length_append, List.length_singleton] at bound
        change prefixWord.length < j.val at above
        omega⟩

theorem last_a_sentence_language : sentenceLanguage (finalLetter false) = ends_in_a_dfa.accepts := by
  ext word
  exact (finalLetter_holds false word).trans (ends_in_a_dfa_accepts word).symm

theorem last_a_sentence_rejects_empty : [] ∉ sentenceLanguage (finalLetter false) := by
  intro member
  obtain ⟨x, equality⟩ := (finalLetter_holds false []).mp member
  have impossible := congrArg List.length equality
  simp at impossible

/-- Math Workspace anchor: h-fdd6c38dffc83ad1 (last a sentence monoid aperiodic). -/
theorem last_a_sentence_monoid_aperiodic (t : SyntacticWordMonoid (sentenceLanguage (finalLetter false))) :
    t * t = t := by
  revert t
  rw [last_a_sentence_language]
  exact last_a_monoid_all_idempotent

def noAdjacentB : Formula Bool 0 :=
  .forallPoint (.forallPoint
    ((Formula.conj (.conj (.letter true 0) (.letter true 1)) (.before 0 1)).implies
      (.existsPoint (.conj (.before 0 2) (.before 2 1)))))

theorem noAdjacentB_rank : noAdjacentB.rank = 3 := rfl

/-- Math Workspace anchor: h-e20c1c3448484a32 (noAdjacentB semantics). -/
theorem noAdjacentB_semantics (word : List Bool) :
    word ∈ sentenceLanguage noAdjacentB ↔
      ∀ i j : Fin word.length, word.get i = true → word.get j = true → i < j →
        ∃ k : Fin word.length, i < k ∧ k < j := by
  change (Formula.forallPoint _).Holds (wordPositions word) (fun i : Fin 0 => i.elim0) ↔ _
  rw [Formula.holds_forallPoint]
  apply forall_congr'
  intro i
  rw [Formula.holds_forallPoint]
  apply forall_congr'
  intro j
  rw [Formula.holds_implies]
  change ((word.get i = true ∧ word.get j = true) ∧
    (i : Fin word.length).val < (j : Fin word.length).val →
    ∃ k : Fin word.length, (i : Fin word.length).val < k.val ∧ k.val < (j : Fin word.length).val) ↔ _
  exact ⟨fun h hi hj lt => h ⟨⟨hi, hj⟩, lt⟩, fun h ⟨⟨hi, hj⟩, lt⟩ => h hi hj lt⟩

theorem adjacent_b_infix_iff (word : List Bool) :
    [true, true] <:+: word ↔
      ∃ i j : Fin word.length, j.val = i.val + 1 ∧ word.get i = true ∧ word.get j = true := by
  rw [List.infix_iff_getElem?]
  constructor
  · rintro ⟨offset, fits, reads⟩
    let i : Fin word.length := ⟨offset, by simp at fits; omega⟩
    let j : Fin word.length := ⟨offset + 1, by simp at fits; omega⟩
    have first : word[i.val]? = some true := by simpa [i] using reads 0 (by decide)
    have second : word[j.val]? = some true := by simpa [j, Nat.add_comm] using reads 1 (by decide)
    rw [getElem?_pos word i.val i.isLt] at first
    rw [getElem?_pos word j.val j.isLt] at second
    exact ⟨i, j, rfl, Option.some.inj first, Option.some.inj second⟩
  · rintro ⟨i, j, consecutive, first, second⟩
    refine ⟨i.val, by have bound := j.isLt; simp; omega, ?_⟩
    intro k fits
    have choice : k = 0 ∨ k = 1 := by simp at fits; omega
    rcases choice with rfl | rfl
    · have atI : word[i.val]? = some true := (getElem?_pos word i.val i.isLt).trans (congrArg some first)
      simpa using atI
    · have atJ : word[j.val]? = some true := (getElem?_pos word j.val j.isLt).trans (congrArg some second)
      simpa [consecutive, Nat.add_comm] using atJ

theorem noAdjacentB_iff_no_infix (word : List Bool) :
    word ∈ sentenceLanguage noAdjacentB ↔ ¬ [true, true] <:+: word := by
  rw [noAdjacentB_semantics, adjacent_b_infix_iff]
  constructor
  · rintro all ⟨i, j, consecutive, hi, hj⟩
    have increasing : i < j := by change i.val < j.val; omega
    obtain ⟨k, after, before⟩ := all i j hi hj increasing
    change i.val < k.val at after
    change k.val < j.val at before
    omega
  · intro none i j hi hj increasing
    change i.val < j.val at increasing
    by_cases gap : i.val + 1 < j.val
    · let k : Fin word.length := ⟨i.val + 1, gap.trans j.isLt⟩
      exact ⟨k, (Nat.lt_succ_self i.val : i.val < k.val), gap⟩
    · exact (none ⟨i, j, by omega, hi, hj⟩).elim

theorem adjacent_b_is_concatenation (word : List Bool) :
    word ∈ (((0 : Language Bool)ᶜ * ({[true, true]} : Language Bool)) * (0 : Language Bool)ᶜ) ↔
      [true, true] <:+: word := by
  have everyWord (w : List Bool) : w ∈ (0 : Language Bool)ᶜ := fun impossible => impossible
  rw [Language.mem_mul]
  constructor
  · rintro ⟨segment, segmentMember, suffixWord, _, rfl⟩
    obtain ⟨prefixWord, _, middle, middleMember, rfl⟩ := Language.mem_mul.mp segmentMember
    obtain rfl : middle = [true, true] := middleMember
    exact ⟨prefixWord, suffixWord, rfl⟩
  · rintro ⟨prefixWord, suffixWord, rfl⟩
    exact ⟨prefixWord ++ [true, true], Language.mem_mul.mpr
      ⟨prefixWord, everyWord _, [true, true], rfl, rfl⟩, suffixWord, everyWord _, rfl⟩

/-- Math Workspace anchor: h-e20c1c3448484a32 (noAdjacentB star free expression). -/
theorem noAdjacentB_star_free_expression :
    sentenceLanguage noAdjacentB =
      (((0 : Language Bool)ᶜ * ({[true, true]} : Language Bool)) * (0 : Language Bool)ᶜ)ᶜ := by
  ext word
  exact (noAdjacentB_iff_no_infix word).trans (not_congr (adjacent_b_is_concatenation word)).symm

end MathLibrary.MathematicalComputerScience.FiniteWordFO
