import MathLibrary.MathematicalComputerScience.ReachableDFA
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Synchronous products of deterministic automata

The two transitions update their own coordinates while reading the same letter.
The accepting set is any chosen subset of the product type.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w}

/-- Run two total transition functions synchronously with an arbitrary accepting set.

Math Workspace anchor: h-f02e627e378ec029 -/
def product_dfa (M : DFA α σ) (N : DFA α τ) (accepting : Set (σ × τ)) : DFA α (σ × τ) where
  step := fun (p, q) a => (M.step p a, N.step q a)
  start := (M.start, N.start)
  accept := accepting

/-- Math Workspace anchor: h-0b481fa33348963a ( product dfa eval from ). -/
theorem product_dfa_eval_from (M : DFA α σ) (N : DFA α τ) (accepting : Set (σ × τ))
    (p : σ) (q : τ) (word : List α) :
    (product_dfa M N accepting).evalFrom (p, q) word = (M.evalFrom p word, N.evalFrom q word) := by
  induction word generalizing p q with
  | nil => rfl
  | cons a word ih =>
    simp only [DFA.evalFrom_cons]
    exact ih (M.step p a) (N.step q a)

theorem product_dfa_eval (M : DFA α σ) (N : DFA α τ) (accepting : Set (σ × τ)) (word : List α) :
    (product_dfa M N accepting).eval word = (M.eval word, N.eval word) :=
  product_dfa_eval_from M N accepting M.start N.start word

/-- Math Workspace anchor: h-f3b11c06cb85cbee ( product reachable card bounds ). -/
theorem product_reachable_card_bounds {σ τ : Type v} [Finite σ] [Finite τ]
    (M : DFA α σ) (N : DFA α τ) (accepting : Set (σ × τ))
    (allM : Function.Surjective M.eval) (allN : Function.Surjective N.eval) :
    let reachable := Set.range (product_dfa M N accepting).eval
    max (Nat.card σ) (Nat.card τ) ≤ Nat.card reachable ∧
      Nat.card reachable ≤ Nat.card σ * Nat.card τ := by
  classical
  letI := Fintype.ofFinite σ
  letI := Fintype.ofFinite τ
  dsimp
  let reachable := Set.range (product_dfa M N accepting).eval
  letI : Finite reachable := Finite.of_injective (fun p : reachable => p.val) Subtype.val_injective
  let first (p : reachable) := p.val.1
  let second (p : reachable) := p.val.2
  have firstSurjective : Function.Surjective first := by
    intro target
    obtain ⟨word, rwTarget⟩ := allM target
    exact ⟨⟨_, word, rfl⟩, by
      change ((product_dfa M N accepting).eval word).1 = target
      rw [product_dfa_eval, rwTarget]⟩
  have secondSurjective : Function.Surjective second := by
    intro target
    obtain ⟨word, rwTarget⟩ := allN target
    exact ⟨⟨_, word, rfl⟩, by
      change ((product_dfa M N accepting).eval word).2 = target
      rw [product_dfa_eval, rwTarget]⟩
  refine ⟨max_le (Nat.card_le_card_of_surjective first firstSurjective)
    (Nat.card_le_card_of_surjective second secondSurjective), ?_⟩
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective (fun p : reachable => p.val) Subtype.val_injective

/-- The accepting pairs for a witness to failure of language inclusion. -/
def inclusion_counterexample_dfa (M : DFA α σ) (N : DFA α τ) : DFA α (σ × τ) :=
  product_dfa M N (M.accept ×ˢ N.acceptᶜ)

theorem inclusion_counterexample_dfa_accepts (M : DFA α σ) (N : DFA α τ) (word : List α) :
    word ∈ (inclusion_counterexample_dfa M N).accepts ↔ word ∈ M.accepts ∧ word ∉ N.accepts := by
  change ((inclusion_counterexample_dfa M N).eval word).1 ∈ M.accept ∧
    ((inclusion_counterexample_dfa M N).eval word).2 ∉ N.accept ↔
    M.eval word ∈ M.accept ∧ N.eval word ∉ N.accept
  rw [inclusion_counterexample_dfa, product_dfa_eval]

/-- Math Workspace anchor: h-bf288ac9c447042a ( language inclusion iff disjoint reachable ). -/
theorem language_inclusion_iff_disjoint_reachable (M : DFA α σ) (N : DFA α τ) :
    M.accepts ≤ N.accepts ↔
      Disjoint (Set.range (inclusion_counterexample_dfa M N).eval) (M.accept ×ˢ N.acceptᶜ) := by
  classical
  rw [Set.disjoint_left]
  constructor
  · rintro included _ ⟨word, rfl⟩ atBad
    have accepted : word ∈ (inclusion_counterexample_dfa M N).accepts := atBad
    obtain ⟨left, right⟩ := (inclusion_counterexample_dfa_accepts M N word).mp accepted
    exact right (included left)
  · intro noBad word inLeft
    by_contra notInRight
    have accepted := (inclusion_counterexample_dfa_accepts M N word).mpr ⟨inLeft, notInRight⟩
    exact noBad ⟨word, rfl⟩ accepted

/-- Math Workspace anchor: h-bf288ac9c447042a ( language noninclusion short word ). -/
theorem language_noninclusion_short_word [Fintype σ] [Fintype τ] (M : DFA α σ) (N : DFA α τ)
    (notIncluded : ¬ M.accepts ≤ N.accepts) :
    ∃ word : List α, word ∈ M.accepts ∧ word ∉ N.accepts ∧
      word.length < Fintype.card σ * Fintype.card τ := by
  classical
  have nonempty : ∃ word : List α, word ∈ (inclusion_counterexample_dfa M N).accepts := by
    by_contra! empty
    apply notIncluded
    intro word inLeft
    by_contra notInRight
    exact empty word ((inclusion_counterexample_dfa_accepts M N word).mpr ⟨inLeft, notInRight⟩)
  obtain ⟨word, accepts, short, _⟩ := shortest_accepted_word_lt_card
    (inclusion_counterexample_dfa M N) nonempty
  obtain ⟨inLeft, notInRight⟩ := (inclusion_counterexample_dfa_accepts M N word).mp accepts
  exact ⟨word, inLeft, notInRight, by simpa only [Fintype.card_prod] using short⟩

end MathLibrary.MathematicalComputerScience
