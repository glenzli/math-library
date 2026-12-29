import MathLibrary.MathematicalComputerScience.DFABreadthFirst
import MathLibrary.MathematicalComputerScience.DeterministicProducts
import Mathlib.Data.Nat.Find

/-!
# Certifying equivalence and finding a shortest disagreement

The product's disagreement states describe the symmetric difference.
A finite breadth-first search yields a witness at the first depth with a
disagreement, or the closed set of all reachable pairs.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

variable {α σ τ : Type*}

def disagreement_dfa (M : DFA α σ) (N : DFA α τ) : DFA α (σ × τ) :=
  product_dfa M N {q | ¬ (q.1 ∈ M.accept ↔ q.2 ∈ N.accept)}

/-- Math Workspace anchor: h-e703e59aac80d5b8 (Disagreement in the product is exactly word disagreement). -/
theorem disagreement_dfa_accepts (M : DFA α σ) (N : DFA α τ) (word : List α) :
    word ∈ (disagreement_dfa M N).accepts ↔ ¬ (word ∈ M.accepts ↔ word ∈ N.accepts) := by
  rw [DFA.mem_accepts, disagreement_dfa, product_dfa_eval]
  rfl

theorem equality_iff_no_reachable_disagreement (M : DFA α σ) (N : DFA α τ) :
    M.accepts = N.accepts ↔
      ∀ q ∈ Set.range (disagreement_dfa M N).eval, q ∉ (disagreement_dfa M N).accept := by
  constructor
  · rintro same _ ⟨word, rfl⟩ different
    have differs := (disagreement_dfa_accepts M N word).mp different
    exact differs (by rw [same])
  · intro noDiffers
    ext word
    by_contra differs
    exact noDiffers _ ⟨word, rfl⟩ ((disagreement_dfa_accepts M N word).mpr differs)

/-- A finite certificate need only contain the start, be closed, and match flags. -/
def DFAAgreementCertificate (M : DFA α σ) (N : DFA α τ) (certificate : Set (σ × τ)) : Prop :=
  (M.start, N.start) ∈ certificate ∧
    (∀ p ∈ certificate, ∀ a, (M.step p.1 a, N.step p.2 a) ∈ certificate) ∧
    ∀ p ∈ certificate, p.1 ∈ M.accept ↔ p.2 ∈ N.accept

theorem reachable_agreement_certificate (M : DFA α σ) (N : DFA α τ)
    (equal : M.accepts = N.accepts) :
    DFAAgreementCertificate M N (Set.range (disagreement_dfa M N).eval) := by
  refine ⟨⟨[], rfl⟩, ?_, ?_⟩
  · rintro p ⟨word, reaches⟩ a
    refine ⟨word ++ [a], ?_⟩
    rw [DFA.eval_append_singleton, reaches]
    rfl
  · rintro p ⟨word, reaches⟩
    have flags : word ∈ M.accepts ↔ word ∈ N.accepts := by rw [equal]
    rw [disagreement_dfa, product_dfa_eval] at reaches
    rw [← reaches]
    exact flags

/-- Math Workspace anchor: h-e9107199fb996e04 (Any valid closed agreement certificate implies language equality). -/
theorem agreement_certificate_sound (M : DFA α σ) (N : DFA α τ) {certificate : Set (σ × τ)}
    (valid : DFAAgreementCertificate M N certificate) : M.accepts = N.accepts := by
  have stays (word : List α) : (M.eval word, N.eval word) ∈ certificate := by
    induction word using List.reverseRecOn with
    | nil => exact valid.1
    | append_singleton word a ih =>
      rw [DFA.eval_append_singleton, DFA.eval_append_singleton]
      exact valid.2.1 (M.eval word, N.eval word) ih a
  exact Set.ext (fun word => valid.2.2 _ (stays word))

def DFAComparisonValid (M : DFA α σ) (N : DFA α τ) : Sum (List α) (Finset (σ × τ)) → Prop
  | .inl word => (¬ (word ∈ M.accepts ↔ word ∈ N.accepts)) ∧
      ∀ other : List α, (¬ (other ∈ M.accepts ↔ other ∈ N.accepts)) → word.length ≤ other.length
  | .inr certificate =>
      DFAAgreementCertificate M N (certificate : Set (σ × τ)) ∧
      (certificate : Set (σ × τ)) = Set.range (disagreement_dfa M N).eval

/-- Math Workspace anchor: h-e9107199fb996e04 (First breadth-first disagreement or a verified finite certificate).

Search the breadth-first balls for the first disagreement depth. In that
ball choose a reaching path. If all depths through the state bound agree,
return the last ball itself as a finite equivalence certificate. -/
noncomputable def dfa_comparison_search [Fintype α] [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] (M : DFA α σ) (N : DFA α τ) :
    {result : Sum (List α) (Finset (σ × τ)) // DFAComparisonValid M N result} := by
  classical
  let machine := disagreement_dfa M N
  let bound := Fintype.card (σ × τ) - 1
  by_cases found : ∃ n : ℕ, n ≤ bound ∧ ∃ q ∈ dfa_bfs_ball machine n, q ∈ machine.accept
  · let depth := Nat.find found
    have atDepth := Nat.find_spec found
    let q := atDepth.2.choose
    have qOK : q ∈ dfa_bfs_ball machine depth ∧ q ∈ machine.accept := atDepth.2.choose_spec
    have reaching := (mem_dfa_bfs_ball machine depth q).mp qOK.1
    let word := reaching.choose
    have wordOK : word.length ≤ depth ∧ machine.eval word = q := reaching.choose_spec
    have difference : ∀ w : List α, w ∈ machine.accepts ↔
        ¬ (w ∈ M.accepts ↔ w ∈ N.accepts) := disagreement_dfa_accepts M N
    refine ⟨.inl word, ⟨(difference word).mp ?_, ?_⟩⟩
    · rw [DFA.mem_accepts, wordOK.2]
      exact qOK.2
    · intro other different
      by_cases within : other.length ≤ bound
      · have inBall : machine.eval other ∈ dfa_bfs_ball machine other.length :=
          (mem_dfa_bfs_ball machine _ _).mpr ⟨other, Nat.le_refl _, rfl⟩
        exact wordOK.1.trans
          (Nat.find_min' found ⟨within, machine.eval other, inBall, (difference other).mpr different⟩)
      · omega
  · have allReachable : (dfa_bfs_ball machine bound : Set (σ × τ)) = Set.range machine.eval :=
      dfa_bfs_ball_state_bound machine
    have equal := (equality_iff_no_reachable_disagreement M N).mpr (by
      intro q reached different
      have inBall : q ∈ dfa_bfs_ball machine bound := by
        rwa [← allReachable] at reached
      exact found ⟨bound, Nat.le_refl _, q, inBall, different⟩)
    exact ⟨.inr (dfa_bfs_ball machine bound),
      ⟨allReachable.symm ▸ reachable_agreement_certificate M N equal, allReachable⟩⟩

end MathLibrary.MathematicalComputerScience
