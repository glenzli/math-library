import Mathlib.Computability.DFA

/-!
# Reading words in a deterministic automaton

The standard transition and language constructions come from Mathlib.
This module proves uniqueness of the textbook recursion and constructs the
two machines for an empty alphabet.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

universe u v

/-- Math Workspace anchor: h-7ebe35a57779e290 (Uniqueness of the last-letter recursion). -/
theorem eval_from_eq_of_nil_and_snoc {α : Type u} {σ : Type v} (M : DFA α σ)
    (run : σ → List α → σ) (empty : ∀ q, run q [] = q)
    (snoc : ∀ q w a, run q (w ++ [a]) = M.step (run q w) a) :
    run = M.evalFrom := by
  funext q w
  induction w using List.reverseRecOn with
  | nil => exact empty q
  | append_singleton w a ih =>
    rw [snoc, DFA.evalFrom_append_singleton, ih]

/-- A transition with an empty alphabet has no cases. The single state
accepts exactly when the chosen Boolean is true. -/
def empty_alphabet_dfa (α : Type u) [IsEmpty α] (acceptsEmpty : Bool) : DFA α Unit where
  step := fun _ a => isEmptyElim a
  start := ()
  accept := {_q : Unit | acceptsEmpty = true}

/-- The one-state construction selects the required empty-alphabet language. -/
theorem empty_alphabet_dfa_accepts {α : Type u} [IsEmpty α] (acceptsEmpty : Bool) :
    (empty_alphabet_dfa α acceptsEmpty).accepts = if acceptsEmpty then 1 else 0 := by
  ext w
  cases w with
  | nil =>
    cases acceptsEmpty
    · change (false = true) ↔ False
      simp
    · change (true = true) ↔ ([] : List α) = []
      simp
  | cons a _ => exact isEmptyElim a

/-- Math Workspace anchor: h-6b3a6f92eee148c7 (The two empty-alphabet languages). -/
theorem empty_alphabet_languages {α : Type u} [IsEmpty α] (L : Language α) :
    (L = 0 ∨ L = 1) ∧ L.IsRegular := by
  classical
  have casesL : L = 0 ∨ L = 1 := by
    by_cases emptyMember : [] ∈ L
    · right
      ext w
      cases w with
      | nil =>
        change [] ∈ L ↔ ([] : List α) = []
        simp [emptyMember]
      | cons a _ => exact isEmptyElim a
    · left
      ext w
      cases w with
      | nil =>
        change [] ∈ L ↔ False
        simp [emptyMember]
      | cons a _ => exact isEmptyElim a
  refine ⟨casesL, ?_⟩
  rcases casesL with rfl | rfl
  · exact ⟨Unit, inferInstance, empty_alphabet_dfa α false, empty_alphabet_dfa_accepts false⟩
  · exact ⟨Unit, inferInstance, empty_alphabet_dfa α true, empty_alphabet_dfa_accepts true⟩

theorem empty_alphabet_complement {α : Type u} [IsEmpty α] (acceptsEmpty : Bool) :
    ((empty_alphabet_dfa α acceptsEmpty)ᶜ).accepts =
      (empty_alphabet_dfa α (!acceptsEmpty)).accepts := by
  rw [DFA.accepts_compl]
  ext w
  cases w with
  | nil =>
    change (¬ acceptsEmpty = true) ↔ (!acceptsEmpty) = true
    cases acceptsEmpty <;> decide
  | cons a _ => exact isEmptyElim a

end MathLibrary.MathematicalComputerScience
