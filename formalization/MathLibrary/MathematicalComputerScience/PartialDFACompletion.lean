import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option

/-!
# Completing a partial transition table

An undefined transition leads to a new absorbing state. This gives a complete
automaton whose language can be complemented using the standard construction.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

universe u v

variable {α : Type u} {σ : Type v}

/-- The partial transition defined by a function on its specified domain. -/
noncomputable def partial_transition_of_domain (D : Set (σ × α)) (transition : D → σ) :
    σ → α → Option σ := by
  classical
  exact fun q a => if defined : (q, a) ∈ D then some (transition ⟨(q, a), defined⟩) else none

/-- Read a word, returning no state as soon as a transition is missing. -/
def partial_run (step : σ → α → Option σ) : σ → List α → Option σ
  | q, [] => some q
  | q, a :: w => (step q a).bind (fun r => partial_run step r w)

/-- The language of a partial table with immediate rejection on failure. -/
def partial_accepts (step : σ → α → Option σ) (start : σ) (accept : Set σ) : Language α :=
  {w | ∃ q, partial_run step start w = some q ∧ q ∈ accept}

/-- Add one state, represented by `none`, and keep the old accepting states. -/
def partial_completion (step : σ → α → Option σ) (start : σ) (accept : Set σ) :
    DFA α (Option σ) where
  step := fun q a => q.bind (fun r => step r a)
  start := some start
  accept := {r | ∃ q, r = some q ∧ q ∈ accept}

theorem partial_completion_run_none (step : σ → α → Option σ) (start : σ) (accept : Set σ)
    (w : List α) : (partial_completion step start accept).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    exact ih

theorem partial_completion_run_some (step : σ → α → Option σ) (start : σ) (accept : Set σ)
    (q : σ) (w : List α) :
    (partial_completion step start accept).evalFrom (some q) w = partial_run step q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    change (partial_completion step start accept).evalFrom (step q a) w = _
    rw [partial_run]
    cases step q a with
    | none => exact partial_completion_run_none step start accept w
    | some r => exact ih r

theorem partial_completion_accepts (step : σ → α → Option σ) (start : σ) (accept : Set σ) :
    (partial_completion step start accept).accepts = partial_accepts step start accept := by
  ext w
  simp only [DFA.mem_accepts, DFA.eval]
  change (∃ q, (partial_completion step start accept).evalFrom (some start) w = some q ∧ q ∈ accept)
    ↔ ∃ q, partial_run step start w = some q ∧ q ∈ accept
  rw [partial_completion_run_some]

/-- After complementing, the added state and precisely the old rejecting states accept. -/
theorem partial_completion_complement_accept_states (step : σ → α → Option σ) (start : σ)
    (accept : Set σ) :
    none ∈ (partial_completion step start accept)ᶜ.accept ∧
      ∀ q : σ, some q ∈ (partial_completion step start accept)ᶜ.accept ↔ q ∉ accept := by
  change (¬ ∃ q, (none : Option σ) = some q ∧ q ∈ accept) ∧
    ∀ q, (¬ ∃ r, some q = some r ∧ r ∈ accept) ↔ q ∉ accept
  simp

/-- Math Workspace anchor: h-efe5dd957d6ed53f (One added state recognizes the complement). -/
theorem partial_completion_complement [Fintype σ] (D : Set (σ × α)) (transition : D → σ)
    (start : σ) (accept : Set σ) :
    (Fintype.card (Option σ) = Fintype.card σ + 1) ∧
      ((partial_completion (partial_transition_of_domain D transition) start accept)ᶜ).accepts =
        (partial_accepts (partial_transition_of_domain D transition) start accept)ᶜ := by
  constructor
  · simp
  · rw [DFA.accepts_compl, partial_completion_accepts]

/-- Math Workspace anchor: h-6c9c1c6069bbc9cd (Flipping a partial table can fail). -/
theorem missing_transition_flip_counterexample :
    partial_accepts (fun (_ _ : Unit) => none) () Set.univ = 1 ∧
      partial_accepts (fun (_ _ : Unit) => none) () ∅ = 0 ∧
      [()] ∈ (partial_accepts (fun (_ _ : Unit) => none) () Set.univ)ᶜ := by
  refine ⟨?_, ?_, ?_⟩
  · ext w
    cases w with
    | nil =>
      change (∃ q : Unit, some () = some q ∧ q ∈ Set.univ) ↔ ([] : List Unit) = []
      simp
    | cons a w =>
      change (∃ q : Unit, (none : Option Unit) = some q ∧ q ∈ Set.univ) ↔ a :: w = []
      simp
  · ext w
    simp [partial_accepts, Language.zero_def]
  · change ¬ ∃ q, partial_run (fun (_ _ : Unit) => none) () [()] = some q ∧ q ∈ Set.univ
    simp [partial_run]

end MathLibrary.MathematicalComputerScience
