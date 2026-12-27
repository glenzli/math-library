import MathLibrary.Combinatorics.AttributeClosure.PseudoIntents.CanonicalBasis.Definitions

/-! # Minimum number of implications on a fixed finite attribute set -/

namespace MathLibrary.Combinatorics.AttributeClosure.PseudoIntents

open Forward

variable {α : Type*} [DecidableEq α]

private theorem find_violation {rules : Finset (Rule α)} {S : Finset α}
    (notModel : ¬ Model rules S) :
    ∃ rule ∈ rules, rule.premise ⊆ S ∧ ¬ rule.conclusion ⊆ S := by
  classical
  by_contra missing
  apply notModel
  intro rule present contains
  by_contra failed
  exact missing ⟨rule, present, contains, failed⟩

variable [Fintype α]

/-- Incomparable pseudo-intents have a closed intersection. -/
theorem inter_closed_of_incomparable (c : ClosureOperator (Finset α)) {P Q : Finset α}
    (pseudoP : IsPseudoIntent c P) (pseudoQ : IsPseudoIntent c Q)
    (notPQ : ¬ P ⊆ Q) (notQP : ¬ Q ⊆ P) : c.IsClosed (P ∩ Q) := by
  by_contra openIntersection
  have notModel : ¬ Model (canonicalBasis c) (P ∩ Q) :=
    fun model => openIntersection ((canonical_models_iff_closed c _).mp model)
  obtain ⟨rule, present, included, rejected⟩ := find_violation notModel
  obtain ⟨pseudoR, closureR⟩ := (mem_canonicalBasis c rule).mp present
  obtain ⟨inP, inQ⟩ := Finset.subset_inter_iff.mp included
  have properP : rule.premise ⊂ P :=
    Finset.ssubset_iff_subset_ne.mpr ⟨inP, fun equal => notPQ (equal ▸ inQ)⟩
  have properQ : rule.premise ⊂ Q :=
    Finset.ssubset_iff_subset_ne.mpr ⟨inQ, fun equal => notQP (equal ▸ inP)⟩
  apply rejected
  rw [closureR]
  exact Finset.subset_inter
    (((isPseudoIntent_iff c P).mp pseudoP).2 _ properP pseudoR)
    (((isPseudoIntent_iff c Q).mp pseudoQ).2 _ properQ pseudoR)

/-- A rule valid on all closed sets can fail on at most one pseudo-intent. -/
theorem violating_pseudoIntent_unique (c : ClosureOperator (Finset α)) (rule : Rule α)
    (valid : ∀ S, c.IsClosed S → rule.premise ⊆ S → rule.conclusion ⊆ S)
    {P Q : Finset α} (pseudoP : IsPseudoIntent c P) (pseudoQ : IsPseudoIntent c Q)
    (inP : rule.premise ⊆ P) (inQ : rule.premise ⊆ Q)
    (failsP : ¬ rule.conclusion ⊆ P) (failsQ : ¬ rule.conclusion ⊆ Q) : P = Q := by
  have sound : rule.conclusion ⊆ c rule.premise :=
    valid _ (c.isClosed_closure _) (c.le_closure _)
  by_contra unequal
  by_cases pq : P ⊆ Q
  · have strict : P ⊂ Q := Finset.ssubset_iff_subset_ne.mpr ⟨pq, unequal⟩
    exact failsQ (sound.trans ((c.monotone inP).trans
      (((isPseudoIntent_iff c Q).mp pseudoQ).2 P strict pseudoP)))
  by_cases qp : Q ⊆ P
  · have strict : Q ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨qp, Ne.symm unequal⟩
    exact failsP (sound.trans ((c.monotone inQ).trans
      (((isPseudoIntent_iff c P).mp pseudoP).2 Q strict pseudoQ)))
  have closed := inter_closed_of_incomparable c pseudoP pseudoQ pq qp
  have contained := valid _ closed (Finset.subset_inter inP inQ)
  exact failsP (Finset.subset_inter_iff.mp contained).1

/-- The finite family counted in the lower bound. -/
noncomputable def pseudoIntentFamily (c : ClosureOperator (Finset α)) : Finset (Finset α) := by
  classical
  exact Finset.univ.filter (IsPseudoIntent c)

omit [DecidableEq α] in
theorem mem_pseudoIntentFamily (c : ClosureOperator (Finset α)) (P : Finset α) :
    P ∈ pseudoIntentFamily c ↔ IsPseudoIntent c P := by
  classical
  simp [pseudoIntentFamily]

theorem canonicalBasis_card (c : ClosureOperator (Finset α)) :
    (canonicalBasis c).card = (pseudoIntentFamily c).card := by
  classical
  change ((pseudoIntentFamily c).image
    (fun P => (⟨P, c P⟩ : Rule α))).card = (pseudoIntentFamily c).card
  exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Rule.premise h)

/-- Every equivalent rule system contains at least one distinct witness per pseudo-intent. -/
theorem pseudoIntent_count_le (c : ClosureOperator (Finset α)) (rules : Finset (Rule α))
    (represents : ∀ X, saturate rules X = c X) : (pseudoIntentFamily c).card ≤ rules.card := by
  classical
  have model_iff_closed (X : Finset α) : Model rules X ↔ c.IsClosed X := by
    rw [← saturate_eq_iff_model, c.isClosed_iff, represents]
    rfl
  have witnesses (P : Finset α) (pseudo : IsPseudoIntent c P) :
      ∃ r ∈ rules, r.premise ⊆ P ∧ ¬ r.conclusion ⊆ P := by
    apply find_violation
    intro model
    exact ((isPseudoIntent_iff c P).mp pseudo).1 (((model_iff_closed P).mp model).closure_eq.symm)
  let witness (P : Finset α) : Rule α :=
    if h : IsPseudoIntent c P then Classical.choose (witnesses P h) else ⟨∅, ∅⟩
  have spec (P : Finset α) (pseudo : IsPseudoIntent c P) :
      witness P ∈ rules ∧ (witness P).premise ⊆ P ∧ ¬ (witness P).conclusion ⊆ P := by
    simpa only [witness, dif_pos pseudo] using Classical.choose_spec (witnesses P pseudo)
  have maps (P : Finset α) (present : P ∈ pseudoIntentFamily c) : witness P ∈ rules :=
    (spec P ((mem_pseudoIntentFamily c P).mp present)).1
  refine Finset.card_le_card_of_injOn witness maps ?_
  intro P presentP Q presentQ same
  have pseudoP := (mem_pseudoIntentFamily c P).mp presentP
  have pseudoQ := (mem_pseudoIntentFamily c Q).mp presentQ
  have ⟨inRules, inP, failsP⟩ := spec P pseudoP
  have ⟨_, inQ, failsQ⟩ := spec Q pseudoQ
  rw [← same] at inQ failsQ
  exact violating_pseudoIntent_unique c (witness P)
    (fun S closed => (model_iff_closed S).mpr closed (witness P) inRules)
    pseudoP pseudoQ inP inQ failsP failsQ

/-- The canonical basis attains the lower bound on the fixed attribute set. -/
theorem canonicalBasis_minimum (c : ClosureOperator (Finset α)) (rules : Finset (Rule α))
    (represents : ∀ X, saturate rules X = c X) :
    (canonicalBasis c).card ≤ rules.card := by
  rw [canonicalBasis_card]
  exact pseudoIntent_count_le c rules represents

end MathLibrary.Combinatorics.AttributeClosure.PseudoIntents
