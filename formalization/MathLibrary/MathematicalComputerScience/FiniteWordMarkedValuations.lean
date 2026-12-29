import MathLibrary.MathematicalComputerScience.DFAAlphabetProjection
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn

/-!
# Finite-word position and set columns

Each first-order column marks exactly one position. Each set column is an
arbitrary Boolean predicate on positions. The validity machine remembers
zero, one, or at least two marks in each first-order column.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

abbrev MSOMarkedLetter (α : Type*) (r s : ℕ) := α × (Fin r → Bool) × (Fin s → Bool)

def valid_marked_words (α : Type*) (r s : ℕ) : Language (MSOMarkedLetter α r s) :=
  {word | ∀ x : Fin r, word.countP (fun letter => letter.2.1 x) = 1}

def marked_validity_dfa (α : Type*) (r s : ℕ) :
    DFA (MSOMarkedLetter α r s) (Fin r → Fin 3) where
  start := fun _ => 0
  step state letter x :=
    ⟨min ((state x).val + if letter.2.1 x then 1 else 0) 2,
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)⟩
  accept := {state | ∀ x, state x = 1}

theorem marked_validity_eval {α : Type*} {r s : ℕ} (word : List (MSOMarkedLetter α r s))
    (x : Fin r) :
    (((marked_validity_dfa α r s).eval word) x).val = min (word.countP (fun letter => letter.2.1 x)) 2 := by
  induction word using List.reverseRecOn with
  | nil => rfl
  | append_singleton word a ih =>
    rw [DFA.eval_append_singleton, List.countP_append, List.countP_singleton]
    change min ((((marked_validity_dfa α r s).eval word) x).val + if a.2.1 x then 1 else 0) 2 = _
    rw [ih]
    split <;> omega

/-- Math Workspace anchor: h-abe3feb75f4cd99c (Exactly the legal isolated position marks are recognized). -/
theorem marked_validity_dfa_accepts (α : Type*) (r s : ℕ) :
    (marked_validity_dfa α r s).accepts = valid_marked_words α r s := by
  ext word
  change (∀ x, (marked_validity_dfa α r s).eval word x = 1) ↔
    ∀ x, word.countP (fun letter => letter.2.1 x) = 1
  constructor
  · intro accepts x
    have numeric := congrArg Fin.val (accepts x)
    rw [marked_validity_eval] at numeric
    change min (word.countP (fun letter => letter.2.1 x)) 2 = 1 at numeric
    omega
  · intro marks x
    apply Fin.ext
    rw [marked_validity_eval, marks x]
    rfl

theorem valid_marked_words_isRegular (α : Type*) (r s : ℕ) :
    (valid_marked_words α r s).IsRegular :=
  ⟨Fin r → Fin 3, inferInstance, marked_validity_dfa α r s, marked_validity_dfa_accepts α r s⟩

def erase_position_column {α : Type*} {r s : ℕ} (letter : MSOMarkedLetter α (r + 1) s) :
    MSOMarkedLetter α r s :=
  (letter.1, fun x => letter.2.1 x.castSucc, letter.2.2)

def erase_set_column {α : Type*} {r s : ℕ} (letter : MSOMarkedLetter α r (s + 1)) :
    MSOMarkedLetter α r s :=
  (letter.1, letter.2.1, fun y => letter.2.2 y.castSucc)

theorem valid_erase_position_column {α : Type*} {r s : ℕ} (word : List (MSOMarkedLetter α (r + 1) s))
    (valid : word ∈ valid_marked_words α (r + 1) s) :
    word.map erase_position_column ∈ valid_marked_words α r s := by
  intro x
  rw [List.countP_map]
  exact valid x.castSucc

theorem valid_erase_set_column {α : Type*} {r s : ℕ} (word : List (MSOMarkedLetter α r (s + 1)))
    (valid : word ∈ valid_marked_words α r (s + 1)) :
    word.map erase_set_column ∈ valid_marked_words α r s := by
  intro x
  rw [List.countP_map]
  exact valid x

theorem countP_one_iff_unique_position {α : Type*} (p : α → Bool) (word : List α) :
    word.countP p = 1 ↔ ∃! i : Fin word.length, p (word.get i) = true := by
  induction word with
  | nil =>
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨i, _⟩
      exact i.elim0
  | cons a word ih =>
    by_cases head : p a = true
    · rw [List.countP_cons_of_pos head]
      constructor
      · intro exactly
        have emptyTail : word.countP p = 0 := by omega
        have none := List.countP_eq_zero.mp emptyTail
        refine ⟨0, head, ?_⟩
        intro i marked
        induction i using Fin.cases with
        | zero => rfl
        | succ i =>
          have absent := none (word.get i) (List.get_mem _ _)
          exact (absent marked).elim
      · rintro ⟨i, marked, unique⟩
        have first : 0 = i := unique 0 head
        have none : word.countP p = 0 := by
          apply List.countP_eq_zero.mpr
          intro a member atA
          obtain ⟨j, rfl⟩ := List.mem_iff_get.mp member
          have impossible : j.succ = (0 : Fin (word.length + 1)) := (unique j.succ atA).trans first.symm
          cases impossible
        omega
    · rw [List.countP_cons_of_neg head, ih]
      constructor
      · rintro ⟨i, found, unique⟩
        refine ⟨i.succ, found, ?_⟩
        intro j marked
        induction j using Fin.cases with
        | zero => exact (head marked).elim
        | succ j => exact congrArg Fin.succ (unique j marked)
      · rintro ⟨i, found, unique⟩
        induction i using Fin.cases with
        | zero => exact (head found).elim
        | succ i =>
          refine ⟨i, found, ?_⟩
          intro j marked
          have values := congrArg Fin.val (unique j.succ marked)
          exact Fin.ext (Nat.succ.inj values)

def encode_mso_valuation {α : Type*} {r s : ℕ} (word : List α)
    (positions : Fin r → Fin word.length) (sets : Fin s → Fin word.length → Bool) :
    List (MSOMarkedLetter α r s) :=
  List.ofFn (fun i => (word.get i, fun x => decide (i = positions x), fun y => sets y i))

theorem encode_mso_plain_word {α : Type*} {r s : ℕ} (word : List α)
    (positions : Fin r → Fin word.length) (sets : Fin s → Fin word.length → Bool) :
    (encode_mso_valuation word positions sets).map Prod.fst = word := by
  rw [encode_mso_valuation, List.map_ofFn]
  exact List.ofFn_get word

theorem encode_mso_valid {α : Type*} {r s : ℕ} (word : List α)
    (positions : Fin r → Fin word.length) (sets : Fin s → Fin word.length → Bool) :
    encode_mso_valuation word positions sets ∈ valid_marked_words α r s := by
  intro x
  apply (countP_one_iff_unique_position _ _).mpr
  let i : Fin (encode_mso_valuation word positions sets).length :=
    (positions x).cast (by simp [encode_mso_valuation])
  refine ⟨i, ?_, ?_⟩
  · simp [i, encode_mso_valuation]
  · intro j marked
    simp only [encode_mso_valuation, List.get_ofFn, decide_eq_true_eq] at marked
    have values := congrArg Fin.val marked
    exact Fin.ext values

theorem encode_mso_injective {α : Type*} {r s : ℕ} (word : List α)
    {p q : Fin r → Fin word.length} {S T : Fin s → Fin word.length → Bool}
    (same : encode_mso_valuation word p S = encode_mso_valuation word q T) : p = q ∧ S = T := by
  have rows := List.ofFn_injective same
  constructor
  · funext x
    have mark := congrArg (fun a : MSOMarkedLetter α r s => a.2.1 x) (congrFun rows (p x))
    change decide (p x = p x) = decide (p x = q x) at mark
    simpa using mark.symm
  · funext y i
    exact congrArg (fun a : MSOMarkedLetter α r s => a.2.2 y) (congrFun rows i)

/-- Math Workspace anchor: h-abe3feb75f4cd99c (Every legal marking encodes genuine position and set values). -/
theorem valid_marked_is_encoding {α : Type*} {r s : ℕ} (marked : List (MSOMarkedLetter α r s))
    (valid : marked ∈ valid_marked_words α r s) :
    ∃ p : Fin r → Fin (marked.map Prod.fst).length,
      ∃ S : Fin s → Fin (marked.map Prod.fst).length → Bool,
        encode_mso_valuation (marked.map Prod.fst) p S = marked := by
  classical
  let base := marked.map Prod.fst
  have sameLength : marked.length = base.length := by simp [base]
  have uniqueMark (x : Fin r) : ∃! i : Fin marked.length, (marked.get i).2.1 x = true :=
    (countP_one_iff_unique_position (fun a => a.2.1 x) marked).mp (valid x)
  let original (x : Fin r) : Fin marked.length := (uniqueMark x).exists.choose
  have chosen (x : Fin r) : (marked.get (original x)).2.1 x = true :=
    (uniqueMark x).exists.choose_spec
  let p (x : Fin r) : Fin base.length := (original x).cast sameLength
  let S (y : Fin s) (i : Fin base.length) : Bool := (marked.get (i.cast sameLength.symm)).2.2 y
  change ∃ (p : Fin r → Fin base.length) (S : Fin s → Fin base.length → Bool),
    encode_mso_valuation base p S = marked
  refine ⟨p, S, ?_⟩
  apply List.ext_getElem
  · simp [encode_mso_valuation, base]
  · intro j left right
    simp only [encode_mso_valuation, List.getElem_ofFn]
    apply Prod.ext
    · simp [base, List.get_eq_getElem]
    · apply Prod.ext
      · funext x
        apply Bool.eq_iff_iff.mpr
        change decide ((⟨j, _⟩ : Fin base.length) = p x) = true ↔ marked[j].2.1 x = true
        rw [decide_eq_true_eq]
        constructor
        · intro equal
          have values := congrArg Fin.val equal
          have state : (⟨j, right⟩ : Fin marked.length) = original x := Fin.ext values
          change (marked.get ⟨j, right⟩).2.1 x = true
          rw [state]
          exact chosen x
        · intro atMark
          have state : (⟨j, right⟩ : Fin marked.length) = original x :=
            (uniqueMark x).unique atMark (chosen x)
          have values := congrArg Fin.val state
          exact Fin.ext values
      · funext y
        rfl

theorem erase_position_from_encoding {α : Type*} {r s : ℕ} (word : List α)
    (p : Fin (r + 1) → Fin word.length) (S : Fin s → Fin word.length → Bool) :
    (encode_mso_valuation word p S).map erase_position_column =
      encode_mso_valuation word (fun x => p x.castSucc) S := by
  rw [encode_mso_valuation, List.map_ofFn, encode_mso_valuation]
  rfl

theorem erase_set_from_encoding {α : Type*} {r s : ℕ} (word : List α)
    (p : Fin r → Fin word.length) (S : Fin (s + 1) → Fin word.length → Bool) :
    (encode_mso_valuation word p S).map erase_set_column =
      encode_mso_valuation word p (fun y => S y.castSucc) := by
  rw [encode_mso_valuation, List.map_ofFn, encode_mso_valuation]
  rfl

theorem erase_column_preserves_plain_position {α : Type*} {r s : ℕ}
    (word : List (MSOMarkedLetter α (r + 1) s)) :
    (word.map erase_position_column).map Prod.fst = word.map Prod.fst := by
  rw [List.map_map]
  rfl

theorem erase_column_preserves_plain_set {α : Type*} {r s : ℕ}
    (word : List (MSOMarkedLetter α r (s + 1))) :
    (word.map erase_set_column).map Prod.fst = word.map Prod.fst := by
  rw [List.map_map]
  rfl

theorem valid_marked_is_encoding_of_plain {α : Type*} {r s : ℕ}
    (marked : List (MSOMarkedLetter α r s)) (word : List α)
    (plain : marked.map Prod.fst = word) (valid : marked ∈ valid_marked_words α r s) :
    ∃ p : Fin r → Fin word.length, ∃ S : Fin s → Fin word.length → Bool,
      encode_mso_valuation word p S = marked := by
  subst word
  exact valid_marked_is_encoding marked valid

end MathLibrary.MathematicalComputerScience
