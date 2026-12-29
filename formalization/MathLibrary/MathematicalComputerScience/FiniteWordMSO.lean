import MathLibrary.MathematicalComputerScience.FiniteWordMSOAtoms

/-!
# MSO formulas on finite words and their marked languages

The two indices are the numbers of free position and set variables.
Quantifiers add the last column of the corresponding kind. The
marked-language interpretation rejects malformed assignments, including
under negation and before projecting an existential witness.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

inductive FiniteWordMSO (α : Type*) : ℕ → ℕ → Type _
  | truth {r s : ℕ} : FiniteWordMSO α r s
  | same {r s} (x y : Fin r) : FiniteWordMSO α r s
  | before {r s} (x y : Fin r) : FiniteWordMSO α r s
  | letter {r s} (a : α) (x : Fin r) : FiniteWordMSO α r s
  | member {r s} (x : Fin r) (Y : Fin s) : FiniteWordMSO α r s
  | and {r s} (left right : FiniteWordMSO α r s) : FiniteWordMSO α r s
  | or {r s} (left right : FiniteWordMSO α r s) : FiniteWordMSO α r s
  | not {r s} (body : FiniteWordMSO α r s) : FiniteWordMSO α r s
  | existsPosition {r s} (body : FiniteWordMSO α (r + 1) s) : FiniteWordMSO α r s
  | existsSet {r s} (body : FiniteWordMSO α r (s + 1)) : FiniteWordMSO α r s

namespace FiniteWordMSO

variable {α : Type*}

/-- Math Workspace anchor: h-5b840fb3fb6e2bf8 (Ordinary finite-word position and monadic-set semantics). -/
def Holds : {r s : ℕ} → FiniteWordMSO α r s → (word : List α) →
    (Fin r → Fin word.length) → (Fin s → Fin word.length → Bool) → Prop
  | _, _, .truth, _, _, _ => True
  | _, _, .same x y, _, p, _ => p x = p y
  | _, _, .before x y, _, p, _ => p x < p y
  | _, _, .letter a x, word, p, _ => word.get (p x) = a
  | _, _, .member x Y, _, p, S => S Y (p x) = true
  | _, _, .and f g, word, p, S => f.Holds word p S ∧ g.Holds word p S
  | _, _, .or f g, word, p, S => f.Holds word p S ∨ g.Holds word p S
  | _, _, .not f, word, p, S => ¬ f.Holds word p S
  | _, _, .existsPosition f, word, p, S => ∃ i : Fin word.length, f.Holds word (Fin.lastCases i p) S
  | _, _, .existsSet f, word, p, S => ∃ U : Fin word.length → Bool, f.Holds word p (Fin.lastCases U S)

def markedLanguage [DecidableEq α] :
    {r s : ℕ} → FiniteWordMSO α r s → Language (MSOMarkedLetter α r s)
  | r, s, .truth => valid_marked_words α r s
  | r, s, .same x y => valid_marked_words α r s ⊓
      letterwise_test_language (fun a => decide (a.2.1 x = a.2.1 y))
  | r, s, .before x y => valid_marked_words α r s ⊓
      first_mark_order_language (fun a => a.2.1 x) (fun a => a.2.1 y)
  | r, s, .letter a x => valid_marked_words α r s ⊓
      letterwise_test_language (fun row => !row.2.1 x || decide (row.1 = a))
  | r, s, .member x Y => valid_marked_words α r s ⊓
      letterwise_test_language (fun row => !row.2.1 x || row.2.2 Y)
  | _, _, .and f g => f.markedLanguage ⊓ g.markedLanguage
  | _, _, .or f g => f.markedLanguage + g.markedLanguage
  | r, s, .not f => valid_marked_words α r s ⊓ f.markedLanguageᶜ
  | _, _, .existsPosition f => Language.map erase_position_column f.markedLanguage
  | _, _, .existsSet f => Language.map erase_set_column f.markedLanguage

theorem markedLanguage_valid [DecidableEq α] {r s : ℕ} (f : FiniteWordMSO α r s) :
    ∀ word ∈ f.markedLanguage, word ∈ valid_marked_words α r s := by
  induction f with
  | truth => exact fun _ h => h
  | same x y => exact fun _ h => h.1
  | before x y => exact fun _ h => h.1
  | letter a x => exact fun _ h => h.1
  | member x Y => exact fun _ h => h.1
  | and f g ihF _ => exact fun word h => ihF word h.1
  | or f g ihF ihG =>
    rintro word (left | right)
    · exact ihF word left
    · exact ihG word right
  | not f _ => exact fun _ h => h.1
  | existsPosition f ih =>
    rintro word ⟨lift, accepted, rfl⟩
    exact valid_erase_position_column lift (ih lift accepted)
  | existsSet f ih =>
    rintro word ⟨lift, accepted, rfl⟩
    exact valid_erase_set_column lift (ih lift accepted)

/-- Math Workspace anchor: h-2bdb2baa0af13df5 (Every formula yields a regular language of legal marks). -/
theorem markedLanguage_regular [DecidableEq α] {r s : ℕ} (f : FiniteWordMSO α r s) :
    f.markedLanguage.IsRegular := by
  induction f with
  | truth => exact valid_marked_words_isRegular _ _ _
  | same x y => exact (valid_marked_words_isRegular _ _ _).inf (letterwise_test_isRegular _)
  | before x y => exact (valid_marked_words_isRegular _ _ _).inf (first_mark_order_isRegular _ _)
  | letter a x => exact (valid_marked_words_isRegular _ _ _).inf (letterwise_test_isRegular _)
  | member x Y => exact (valid_marked_words_isRegular _ _ _).inf (letterwise_test_isRegular _)
  | and f g ihF ihG => exact ihF.inf ihG
  | or f g ihF ihG => exact ihF.add ihG
  | not f ih => exact (valid_marked_words_isRegular _ _ _).inf ih.compl
  | existsPosition f ih => exact isRegular_of_letter_projection ih erase_position_column
  | existsSet f ih => exact isRegular_of_letter_projection ih erase_set_column

private theorem append_position_valuation {k size : ℕ} {p : Fin k → Fin size}
    (extended : Fin (k + 1) → Fin size) (agrees : (fun i => extended i.castSucc) = p) :
    Fin.lastCases (extended (Fin.last k)) p = extended := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => rw [Fin.lastCases_castSucc]; exact (congrFun agrees i).symm

private theorem append_set_valuation {k size : ℕ} {p : Fin k → Fin size → Bool}
    (extended : Fin (k + 1) → Fin size → Bool) (agrees : (fun i => extended i.castSucc) = p) :
    Fin.lastCases (extended (Fin.last k)) p = extended := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => rw [Fin.lastCases_castSucc]; exact (congrFun agrees i).symm

/-- Math Workspace anchor: h-2bdb2baa0af13df5 (Legal encoding preserves truth under the ordinary semantics). -/
theorem encoding_accepts_iff [DecidableEq α] {r s : ℕ} (f : FiniteWordMSO α r s) :
    ∀ (word : List α) (p : Fin r → Fin word.length) (S : Fin s → Fin word.length → Bool),
      encode_mso_valuation word p S ∈ f.markedLanguage ↔ f.Holds word p S := by
  induction f with
  | truth =>
    intro word p S
    exact iff_of_true (encode_mso_valid word p S) trivial
  | same x y =>
    intro word p S
    change (_ ∧ _ ∈ letterwise_test_language _) ↔ p x = p y
    refine (and_iff_right (encode_mso_valid word p S)).trans ?_
    rw [letterwise_test_on_encoding]
    constructor
    · intro same
      simpa using same (p x)
    · intro equal i
      simp [equal]
  | before x y =>
    intro word p S
    change (_ ∧ _ ∈ first_mark_order_language _ _) ↔ p x < p y
    refine (and_iff_right (encode_mso_valid word p S)).trans ?_
    change (encode_mso_valuation word p S).findIdx (fun a => a.2.1 x) <
      (encode_mso_valuation word p S).findIdx (fun a => a.2.1 y) ↔ p x < p y
    rw [first_position_mark_on_encoding, first_position_mark_on_encoding]
    rfl
  | letter a x =>
    intro word p S
    change (_ ∧ _ ∈ letterwise_test_language _) ↔ word.get (p x) = a
    refine (and_iff_right (encode_mso_valid word p S)).trans ?_
    rw [letterwise_test_on_encoding]
    constructor
    · intro reads
      simpa using reads (p x)
    · intro correct i
      by_cases atPosition : i = p x
      · simpa [atPosition] using correct
      · simp [atPosition]
  | member x Y =>
    intro word p S
    change (_ ∧ _ ∈ letterwise_test_language _) ↔ S Y (p x) = true
    refine (and_iff_right (encode_mso_valid word p S)).trans ?_
    rw [letterwise_test_on_encoding]
    constructor
    · intro tagged
      simpa using tagged (p x)
    · intro inside i
      by_cases atPosition : i = p x
      · simp [atPosition, inside]
      · simp [atPosition]
  | and f g ihF ihG =>
    intro word p S
    exact and_congr (ihF word p S) (ihG word p S)
  | or f g ihF ihG =>
    intro word p S
    exact or_congr (ihF word p S) (ihG word p S)
  | not f ih =>
    intro word p S
    change (_ ∧ encode_mso_valuation word p S ∉ f.markedLanguage) ↔ ¬ f.Holds word p S
    exact (and_iff_right (encode_mso_valid word p S)).trans (not_congr (ih word p S))
  | existsPosition f ih =>
    intro word p S
    constructor
    · rintro ⟨lift, accepted, projects⟩
      have plain : lift.map Prod.fst = word := by
        rw [← erase_column_preserves_plain_position, projects, encode_mso_plain_word]
      obtain ⟨pAll, SAll, encoded⟩ := valid_marked_is_encoding_of_plain lift word plain (f.markedLanguage_valid lift accepted)
      rw [← encoded, erase_position_from_encoding] at projects
      obtain ⟨parent, sameSets⟩ := encode_mso_injective word projects
      refine ⟨pAll (Fin.last _), ?_⟩
      rw [append_position_valuation pAll parent, ← sameSets]
      exact (ih word pAll SAll).mp (by rwa [encoded])
    · rintro ⟨i, holds⟩
      refine ⟨encode_mso_valuation word (Fin.lastCases i p) S, (ih word _ _).mpr holds, ?_⟩
      simp [erase_position_from_encoding]
  | existsSet f ih =>
    intro word p S
    constructor
    · rintro ⟨lift, accepted, projects⟩
      have plain : lift.map Prod.fst = word := by
        rw [← erase_column_preserves_plain_set, projects, encode_mso_plain_word]
      obtain ⟨pAll, SAll, encoded⟩ := valid_marked_is_encoding_of_plain lift word plain (f.markedLanguage_valid lift accepted)
      rw [← encoded, erase_set_from_encoding] at projects
      obtain ⟨samePositions, parent⟩ := encode_mso_injective word projects
      refine ⟨SAll (Fin.last _), ?_⟩
      rw [append_set_valuation SAll parent, ← samePositions]
      exact (ih word pAll SAll).mp (by rwa [encoded])
    · rintro ⟨U, holds⟩
      refine ⟨encode_mso_valuation word p (Fin.lastCases U S), (ih word _ _).mpr holds, ?_⟩
      simp [erase_set_from_encoding]

end FiniteWordMSO

end MathLibrary.MathematicalComputerScience
