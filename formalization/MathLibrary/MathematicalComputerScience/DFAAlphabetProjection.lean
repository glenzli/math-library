import Mathlib.Computability.NFA

/-!
# Erasing an alphabet component

For each projected letter the NFA may choose any source letter with that
projection. Its reached-state set therefore records exactly the deterministic
runs along all lifts of the observed word.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

universe u v w

variable {α : Type u} {β : Type v} {σ : Type w}

def project_dfa_letters (M : DFA α σ) (project : α → β) : NFA β σ where
  start := {M.start}
  accept := M.accept
  step := fun q b => {r | ∃ a, project a = b ∧ M.step q a = r}

theorem project_dfa_evalFrom_iff (M : DFA α σ) (project : α → β) (word : List β) (q r : σ) :
    r ∈ (project_dfa_letters M project).evalFrom {q} word ↔
      ∃ lift : List α, lift.map project = word ∧ M.evalFrom q lift = r := by
  induction word generalizing q with
  | nil =>
    constructor
    · intro reached
      exact ⟨[], rfl, (Set.mem_singleton_iff.mp reached).symm⟩
    · rintro ⟨lift, projects, state⟩
      obtain rfl : lift = [] := List.map_eq_nil_iff.mp projects
      exact Set.mem_singleton_iff.mpr state.symm
  | cons b word ih =>
    rw [NFA.evalFrom_cons, NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨mid, starts, reached⟩
      obtain ⟨previous, previousStart, step⟩ := NFA.mem_stepSet.mp starts
      obtain rfl : previous = q := Set.mem_singleton_iff.mp previousStart
      obtain ⟨a, aProjects, aStep⟩ := step
      obtain ⟨lift, liftProjects, reads⟩ := (ih mid).mp reached
      exact ⟨a :: lift, by simp [aProjects, liftProjects], by rw [DFA.evalFrom_cons, aStep, reads]⟩
    · rintro ⟨lift, projects, reads⟩
      cases lift with
      | nil => cases projects
      | cons a lift =>
        obtain ⟨aProjects, liftProjects⟩ := List.cons.inj projects
        refine ⟨M.step q a, NFA.mem_stepSet.mpr ⟨q, rfl, a, aProjects, rfl⟩, ?_⟩
        exact (ih (M.step q a)).mpr ⟨lift, liftProjects, reads⟩

theorem project_dfa_accepts_iff (M : DFA α σ) (project : α → β) (word : List β) :
    word ∈ (project_dfa_letters M project).accepts ↔
      ∃ lift : List α, lift.map project = word ∧ lift ∈ M.accepts := by
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨q, final, reaches⟩
    obtain ⟨lift, projects, rfl⟩ := (project_dfa_evalFrom_iff M project word M.start q).mp reaches
    exact ⟨lift, projects, final⟩
  · rintro ⟨lift, projects, final⟩
    exact ⟨M.eval lift, final, (project_dfa_evalFrom_iff M project word M.start (M.eval lift)).mpr
      ⟨lift, projects, rfl⟩⟩

/-- Math Workspace anchor: h-2bdb2baa0af13df5 (The projected NFA implements real letter erasure). -/
theorem project_dfa_accepts_map (M : DFA α σ) (project : α → β) :
    (project_dfa_letters M project).accepts = Language.map project M.accepts := by
  ext word
  rw [project_dfa_accepts_iff]
  change (∃ lift : List α, lift.map project = word ∧ lift ∈ M.accepts) ↔
    ∃ lift : List α, lift ∈ M.accepts ∧ lift.map project = word
  exact exists_congr (fun _ => and_comm)

theorem isRegular_of_letter_projection {L : Language α} (regular : L.IsRegular) (project : α → β) :
    (Language.map project L).IsRegular := by
  obtain ⟨σ, finite, machine, rfl⟩ := regular
  letI := finite
  let projected := project_dfa_letters machine project
  refine ⟨Set σ, inferInstance, projected.toDFA, ?_⟩
  exact (show projected.toDFA.accepts = projected.accepts from NFA.toDFA_correct).trans
    (project_dfa_accepts_map machine project)

end MathLibrary.MathematicalComputerScience
