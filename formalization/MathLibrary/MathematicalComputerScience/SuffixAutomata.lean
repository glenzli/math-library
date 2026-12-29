import Mathlib.Computability.DFA
import Mathlib.Tactic.FinCases

/-!
# A minimal automaton for the suffix 01

State zero means neither tracked suffix holds. State one records a final zero.
State two records a final zero followed by a one.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

/-- The three-state suffix automaton over zero (`false`) and one (`true`). -/
def suffix_01_dfa : DFA Bool (Fin 3) where
  step := fun state letter => if letter then (if state = 1 then 2 else 0) else 1
  start := 0
  accept := {2}

private theorem snoc_letter_iff (w : List Bool) (a b : Bool) :
    (∃ u, w ++ [a] = u ++ [b]) ↔ a = b := by
  constructor
  · rintro ⟨u, equal⟩
    exact (List.concat_inj.mp (by simpa only [List.concat_eq_append] using equal)).2
  · rintro rfl
    exact ⟨w, rfl⟩

private theorem snoc_01_iff (w : List Bool) (a : Bool) :
    (∃ u, w ++ [a] = u ++ [false, true]) ↔ a = true ∧ ∃ u, w = u ++ [false] := by
  constructor
  · rintro ⟨u, equal⟩
    have same : w.concat a = (u ++ [false]).concat true := by
      simpa only [List.concat_eq_append, List.append_assoc] using equal
    obtain ⟨samePrefix, last⟩ := List.concat_inj.mp same
    exact ⟨last, u, samePrefix⟩
  · rintro ⟨rfl, u, rfl⟩
    exact ⟨u, by simp only [List.append_assoc]; rfl⟩

theorem suffix_01_dfa_run (w : List Bool) :
    (suffix_01_dfa.eval w = 1 ↔ ∃ u, w = u ++ [false]) ∧
      (suffix_01_dfa.eval w = 2 ↔ ∃ u, w = u ++ [false, true]) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [suffix_01_dfa]
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, snoc_letter_iff, snoc_01_iff, ← ih.1]
    change ((if a then (if suffix_01_dfa.eval w = 1 then 2 else 0) else 1 : Fin 3) = 1 ↔ a = false) ∧
       ((if a then (if suffix_01_dfa.eval w = 1 then 2 else 0) else 1 : Fin 3) = 2 ↔
         a = true ∧ suffix_01_dfa.eval w = 1)
    cases a <;> by_cases zero : suffix_01_dfa.eval w = 1 <;>
      simp [zero]

theorem suffix_01_dfa_other_state (w : List Bool) :
    suffix_01_dfa.eval w = 0 ↔
      (¬ ∃ u, w = u ++ [false]) ∧ (¬ ∃ u, w = u ++ [false, true]) := by
  have state_cases (q : Fin 3) : q = 0 ↔ q ≠ 1 ∧ q ≠ 2 := by
    fin_cases q <;> decide
  rw [state_cases, Ne, Ne, (suffix_01_dfa_run w).1, (suffix_01_dfa_run w).2]

/-- Math Workspace anchor: h-24a186d60715c05a (Recognition of the suffix 01). -/
theorem suffix_01_dfa_accepts (w : List Bool) :
    w ∈ suffix_01_dfa.accepts ↔ ∃ u, w = u ++ [false, true] :=
  (suffix_01_dfa_run w).2

theorem suffix_01_dfa_complement :
    (suffix_01_dfaᶜ).start = 0 ∧ (suffix_01_dfaᶜ).step = suffix_01_dfa.step ∧
      (suffix_01_dfaᶜ).accept = {0, 1} ∧
      ∀ w : List Bool, w ∈ (suffix_01_dfaᶜ).accepts ↔ ¬ ∃ u, w = u ++ [false, true] := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · ext q
    change q ≠ 2 ↔ q = 0 ∨ q = 1
    fin_cases q <;> decide
  · intro w
    rw [DFA.accepts_compl]
    change (¬ w ∈ suffix_01_dfa.accepts) ↔ _
    rw [suffix_01_dfa_accepts]

/-- Math Workspace anchor: h-a0eba6c78c166273 (Three distinguishable prefixes). -/
theorem suffix_01_dfa_state_lower_bound {σ : Type*} [Fintype σ] (M : DFA Bool σ)
    (recognizes : ∀ w : List Bool, w ∈ M.accepts ↔ ∃ u, w = u ++ [false, true]) :
    3 ≤ Fintype.card σ := by
  have reject_short (w : List Bool) (length : w.length < 2) : w ∉ M.accepts := by
    intro accepted
    obtain ⟨u, result⟩ := (recognizes w).mp accepted
    simp [result] at length
  have yes : [false, true] ∈ M.accepts := (recognizes _).mpr ⟨[], rfl⟩
  have no_empty : ([] : List Bool) ∉ M.accepts := reject_short [] (by decide)
  have no_zero : [false] ∉ M.accepts := reject_short [false] (by decide)
  have no_one : [true] ∉ M.accepts := reject_short [true] (by decide)
  have empty_ne_zero : M.eval [] ≠ M.eval [false] := by
    intro equal
    apply no_one
    change M.eval [true] ∈ M.accept
    have equalSuffixed : M.eval ([] ++ [true]) = M.eval ([false] ++ [true]) := by
      simp only [DFA.eval_append_singleton, equal]
    change M.eval ([] ++ [true]) ∈ M.accept
    rw [equalSuffixed]
    exact yes
  have empty_ne_pair : M.eval [] ≠ M.eval [false, true] := by
    intro equal
    apply no_empty
    change M.eval [] ∈ M.accept
    rw [equal]
    exact yes
  have zero_ne_pair : M.eval [false] ≠ M.eval [false, true] := by
    intro equal
    apply no_zero
    change M.eval [false] ∈ M.accept
    rw [equal]
    exact yes
  let states (i : Fin 3) : σ :=
    if i = 0 then M.eval [] else if i = 1 then M.eval [false] else M.eval [false, true]
  have distinct : Function.Injective states := by
    intro i j same
    fin_cases i <;> fin_cases j <;>
      simp_all [states]
  simpa using Fintype.card_le_of_injective states distinct

end MathLibrary.MathematicalComputerScience
