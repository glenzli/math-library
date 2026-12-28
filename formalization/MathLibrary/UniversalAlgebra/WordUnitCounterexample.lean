import MathLibrary.UniversalAlgebra.ManySortedWordMonad
import MathLibrary.UniversalAlgebra.ManySortedMonadAlgebra

namespace MathLibrary.UniversalAlgebra.ManySorted.WordMonad

/-- Math Workspace anchor: h-c99bf24f6345b4fa BoolFamily. -/
abbrev BoolFamily : Unit → Type := fun _ => Bool

/-- Math Workspace anchor: h-c99bf24f6345b4fa singletonEvaluation. -/
def singletonEvaluation : List Bool → Bool
  | [a] => a
  | _ => false

/-- Math Workspace anchor: h-c99bf24f6345b4fa unitOnlyEvaluation. -/
noncomputable def unitOnlyEvaluation (s : Unit) :
    termFamily monoidEquations BoolFamily s → BoolFamily s :=
  match s with
  | () => fun a => singletonEvaluation (freeWordEquiv BoolFamily a)

/-- Math Workspace anchor: h-c99bf24f6345b4fa unit_only_evaluation_unit. -/
theorem unit_only_evaluation_unit (s : Unit) (a : BoolFamily s) :
    unitOnlyEvaluation s (freeGenerator monoidEquations s a) = a := by
  cases s
  change singletonEvaluation
    (freeWordEquiv BoolFamily (freeGenerator monoidEquations () a)) = a
  rw [free_word_equiv_generator]
  rfl

/-- Math Workspace anchor: h-c99bf24f6345b4fa emptyWordClass. -/
noncomputable def emptyWordClass : termFamily monoidEquations BoolFamily () :=
  (freeWordEquiv BoolFamily).symm []

/-- Math Workspace anchor: h-c99bf24f6345b4fa trueWordClass. -/
noncomputable def trueWordClass : termFamily monoidEquations BoolFamily () :=
  (freeWordEquiv BoolFamily).symm [true]

/-- Math Workspace anchor: h-c99bf24f6345b4fa witnessWordTable. -/
noncomputable def witnessWordTable :
    termFamily monoidEquations (termFamily monoidEquations BoolFamily) () :=
  (freeWordEquiv (termFamily monoidEquations BoolFamily)).symm
    [emptyWordClass, trueWordClass]

/-- Math Workspace anchor: h-c99bf24f6345b4fa word_table_flatten_word. -/
theorem word_table_flatten_word :
    freeWordEquiv BoolFamily (flatten monoidEquations BoolFamily () witnessWordTable) = [true] := by
  rw [word_equiv_flatten]
  simp [witnessWordTable,emptyWordClass,trueWordClass]

/-- Math Workspace anchor: h-c99bf24f6345b4fa word_table_flatten_eval. -/
theorem word_table_flatten_eval :
    unitOnlyEvaluation () (flatten monoidEquations BoolFamily () witnessWordTable) = true := by
  change singletonEvaluation (freeWordEquiv BoolFamily
    (flatten monoidEquations BoolFamily () witnessWordTable)) = true
  rw [word_table_flatten_word]
  rfl

/-- Math Workspace anchor: h-c99bf24f6345b4fa word_table_inner_evaluations. -/
theorem word_table_inner_evaluations :
    unitOnlyEvaluation () emptyWordClass = false ∧
    unitOnlyEvaluation () trueWordClass = true := by
  constructor
  · simp [unitOnlyEvaluation,emptyWordClass,singletonEvaluation]
  · simp [unitOnlyEvaluation,trueWordClass,singletonEvaluation]

/-- Math Workspace anchor: h-c99bf24f6345b4fa word_table_renamed_word. -/
theorem word_table_renamed_word :
    freeWordEquiv BoolFamily (rename monoidEquations unitOnlyEvaluation () witnessWordTable) =
      [false,true] := by
  rw [word_equiv_rename]
  simp [witnessWordTable,word_table_inner_evaluations.1,word_table_inner_evaluations.2]

/-- Math Workspace anchor: h-c99bf24f6345b4fa word_table_rename_eval. -/
theorem word_table_rename_eval :
    unitOnlyEvaluation () (rename monoidEquations unitOnlyEvaluation () witnessWordTable) = false := by
  change singletonEvaluation (freeWordEquiv BoolFamily
    (rename monoidEquations unitOnlyEvaluation () witnessWordTable)) = false
  rw [word_table_renamed_word]
  rfl

/-- Math Workspace anchor: h-c99bf24f6345b4fa unit_only_evaluation_not_associative. -/
theorem unit_only_evaluation_not_associative :
    ¬ ∀ s (a : termFamily monoidEquations (termFamily monoidEquations BoolFamily) s),
      unitOnlyEvaluation s (flatten monoidEquations BoolFamily s a) =
      unitOnlyEvaluation s (rename monoidEquations unitOnlyEvaluation s a) := by
  intro h
  have h' := h () witnessWordTable
  rw [word_table_flatten_eval,word_table_rename_eval] at h'
  contradiction

/-- Math Workspace anchor: h-c99bf24f6345b4fa unit_only_evaluation_not_monad_algebra. -/
theorem unit_only_evaluation_not_monad_algebra :
    ¬ ∃ C : TermMonadAlgebra monoidEquations BoolFamily, C.alpha = unitOnlyEvaluation := by
  rintro ⟨C,h⟩
  apply unit_only_evaluation_not_associative
  intro s a
  rw [← h]
  exact C.assoc s a

end MathLibrary.UniversalAlgebra.ManySorted.WordMonad
