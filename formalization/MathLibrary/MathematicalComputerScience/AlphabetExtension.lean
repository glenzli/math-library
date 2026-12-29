import MathLibrary.MathematicalComputerScience.PartialDFACompletion

/-!
# Extending an alphabet with a rejecting state

An input letter in the image of the old alphabet uses the unique old
transition. A letter outside the image enters the extra absorbing state.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

universe u v w

variable {α : Type u} {β : Type v} {σ : Type w}

/-- Interpret a letter by its unique old-alphabet preimage when it exists. -/
noncomputable def alphabet_extension_step (embed : α ↪ β) (M : DFA α σ)
    (q : σ) (letter : β) : Option σ := by
  classical
  exact if inImage : letter ∈ Set.range embed then
    some (M.step q (Classical.choose inImage))
  else none

theorem alphabet_extension_step_old (embed : α ↪ β) (M : DFA α σ) (q : σ) (letter : α) :
    alphabet_extension_step embed M q (embed letter) = some (M.step q letter) := by
  classical
  have inImage : embed letter ∈ Set.range embed := ⟨letter, rfl⟩
  have same : Classical.choose inImage = letter := embed.injective (Classical.choose_spec inImage)
  rw [alphabet_extension_step, dif_pos inImage, same]

theorem alphabet_extension_step_new (embed : α ↪ β) (M : DFA α σ) (q : σ) (letter : β)
    (outside : letter ∉ Set.range embed) : alphabet_extension_step embed M q letter = none := by
  classical
  rw [alphabet_extension_step, dif_neg outside]

/-- The alphabet extension uses the original states and one rejecting state. -/
noncomputable def alphabet_extension (embed : α ↪ β) (M : DFA α σ) : DFA β (Option σ) :=
  partial_completion (alphabet_extension_step embed M) M.start M.accept

theorem alphabet_extension_partial_run_map (embed : α ↪ β) (M : DFA α σ) (q : σ) (word : List α) :
    partial_run (alphabet_extension_step embed M) q (word.map embed) = some (M.evalFrom q word) := by
  induction word generalizing q with
  | nil => rfl
  | cons a word ih =>
    simp only [List.map_cons, partial_run, alphabet_extension_step_old, Option.bind_some, DFA.evalFrom_cons]
    exact ih (M.step q a)

theorem alphabet_extension_partial_run_preimage (embed : α ↪ β) (M : DFA α σ) (q r : σ)
    (word : List β) (reads : partial_run (alphabet_extension_step embed M) q word = some r) :
    ∃ oldWord : List α, oldWord.map embed = word ∧ M.evalFrom q oldWord = r := by
  induction word generalizing q with
  | nil => exact ⟨[], rfl, Option.some.inj reads⟩
  | cons a word ih =>
    by_cases inImage : a ∈ Set.range embed
    · obtain ⟨letter, rfl⟩ := inImage
      simp only [partial_run, alphabet_extension_step_old, Option.bind_some] at reads
      obtain ⟨oldWord, maps, dest⟩ := ih (M.step q letter) reads
      exact ⟨letter :: oldWord, by simp [maps], dest⟩
    · simp [partial_run, alphabet_extension_step_new embed M q a inImage] at reads

/-- Math Workspace anchor: h-4232db2ffa941ab7 ( alphabet extension accepts ). -/
theorem alphabet_extension_accepts (embed : α ↪ β) (M : DFA α σ) :
    (alphabet_extension embed M).accepts = Language.map embed M.accepts := by
  rw [alphabet_extension, partial_completion_accepts]
  ext word
  change (∃ q, partial_run (alphabet_extension_step embed M) M.start word = some q ∧ q ∈ M.accept) ↔
    ∃ oldWord : List α, oldWord ∈ M.accepts ∧ oldWord.map embed = word
  constructor
  · rintro ⟨q, reads, inAccept⟩
    obtain ⟨oldWord, maps, dest⟩ := alphabet_extension_partial_run_preimage embed M M.start q word reads
    refine ⟨oldWord, ?_, maps⟩
    change M.evalFrom M.start oldWord ∈ M.accept
    rwa [dest]
  · rintro ⟨oldWord, accepted, rfl⟩
    exact ⟨M.eval oldWord, alphabet_extension_partial_run_map embed M M.start oldWord, accepted⟩

end MathLibrary.MathematicalComputerScience
