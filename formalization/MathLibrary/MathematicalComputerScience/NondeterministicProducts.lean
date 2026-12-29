import Mathlib.Computability.NFA

/-!
# Synchronous products without epsilon moves

A product path needs a path reading the same word in both factors.
Unlike in the deterministic case, one missing continuation prevents any
product path even if the other component accepts.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w}

/-- Pair two epsilon-free transitions and require both final states to accept. -/
def product_nfa (M : NFA α σ) (N : NFA α τ) : NFA α (σ × τ) where
  step := fun q a => M.step q.1 a ×ˢ N.step q.2 a
  start := M.start ×ˢ N.start
  accept := M.accept ×ˢ N.accept

theorem product_nfa_step_set (M : NFA α σ) (N : NFA α τ) (S : Set σ) (T : Set τ) (a : α) :
    (product_nfa M N).stepSet (S ×ˢ T) a = M.stepSet S a ×ˢ N.stepSet T a := by
  ext q
  rcases q with ⟨p, q⟩
  simp only [NFA.mem_stepSet, Set.mem_prod, product_nfa]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, ⟨xp, yq⟩⟩
    exact ⟨⟨x, hx, xp⟩, ⟨y, hy, yq⟩⟩
  · rintro ⟨⟨x, hx, xp⟩, ⟨y, hy, yq⟩⟩
    exact ⟨(x, y), ⟨hx, hy⟩, ⟨xp, yq⟩⟩

/-- Math Workspace anchor: h-9e81f40e3e0bef6b (product nfa eval). -/
theorem product_nfa_eval (M : NFA α σ) (N : NFA α τ) (word : List α) :
    (product_nfa M N).eval word = M.eval word ×ˢ N.eval word := by
  induction word using List.reverseRecOn with
  | nil => rfl
  | append_singleton word a ih => rw [NFA.eval_append_singleton, ih, product_nfa_step_set,
      NFA.eval_append_singleton, NFA.eval_append_singleton]

theorem product_nfa_accepts (M : NFA α σ) (N : NFA α τ) :
    (product_nfa M N).accepts = M.accepts ⊓ N.accepts := by
  ext word
  rw [Language.mem_inf]
  change (∃ r : σ × τ, r ∈ M.accept ×ˢ N.accept ∧ r ∈ (product_nfa M N).eval word) ↔
    (∃ p ∈ M.accept, p ∈ M.eval word) ∧ (∃ q ∈ N.accept, q ∈ N.eval word)
  rw [product_nfa_eval]
  simp only [Set.mem_prod]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, ⟨endsP, endsQ⟩⟩
    exact ⟨⟨p, hp, endsP⟩, ⟨q, hq, endsQ⟩⟩
  · rintro ⟨⟨p, hp, endsP⟩, ⟨q, hq, endsQ⟩⟩
    exact ⟨(p, q), ⟨hp, hq⟩, ⟨endsP, endsQ⟩⟩

end MathLibrary.MathematicalComputerScience
