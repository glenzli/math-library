import MathLibrary.Combinatorics.AttributeClosure.Forward.Saturation
import Mathlib.Data.Fintype.Powerset

namespace MathLibrary.Combinatorics.AttributeClosure.PseudoIntents

variable {α : Type*}

/-- A nonclosed set is a pseudo-intent if it contains the closure of each
pseudo-intent strictly included in it. Every recursive call decreases cardinality. -/
def IsPseudoIntent (c : ClosureOperator (Finset α)) (P : Finset α) : Prop :=
  P ≠ c P ∧ ∀ (Q : Finset α) (_smaller : Q ⊂ P), IsPseudoIntent c Q → c Q ⊆ P
termination_by P.card
decreasing_by exact Finset.card_lt_card _smaller

theorem isPseudoIntent_iff (c : ClosureOperator (Finset α)) (P : Finset α) :
    IsPseudoIntent c P ↔ P ≠ c P ∧ ∀ Q ⊂ P, IsPseudoIntent c Q → c Q ⊆ P := by
  rw [IsPseudoIntent]

/-- The recurrence fixes the predicate independently of the order within a cardinality layer. -/
theorem eq_of_pseudoIntent_recurrence (c : ClosureOperator (Finset α))
    (p : Finset α → Prop)
    (equation : ∀ P, p P ↔ P ≠ c P ∧ ∀ Q ⊂ P, p Q → c Q ⊆ P) (P : Finset α) :
    p P ↔ IsPseudoIntent c P := by
  refine Finset.strongInductionOn P ?_
  intro S smaller
  rw [equation S, isPseudoIntent_iff]
  constructor
  · rintro ⟨notClosed, property⟩
    exact ⟨notClosed, fun Q proper pseudo => property Q proper ((smaller Q proper).mpr pseudo)⟩
  · rintro ⟨notClosed, property⟩
    exact ⟨notClosed, fun Q proper pseudo => property Q proper ((smaller Q proper).mp pseudo)⟩

theorem empty_pseudoIntent_iff (c : ClosureOperator (Finset α)) :
    IsPseudoIntent c ∅ ↔ (∅ : Finset α) ≠ c ∅ := by
  rw [isPseudoIntent_iff]
  simp

variable [DecidableEq α]

/-- Once a premise holds, removing its attributes from the conclusion preserves satisfaction. -/
theorem conclusion_diff_iff (c : ClosureOperator (Finset α)) {P X : Finset α} (includes : P ⊆ X) :
    c P \ P ⊆ X ↔ c P ⊆ X := by
  constructor
  · intro remaining x hx
    by_cases inPremise : x ∈ P
    · exact includes inPremise
    · exact remaining (Finset.mem_sdiff.mpr ⟨hx, inPremise⟩)
  · intro full x hx
    exact full (Finset.mem_sdiff.mp hx).1

variable [Fintype α]

/-- The actual finite family of rules P ⇒ c(P) indexed by the pseudo-intents. -/
noncomputable def canonicalBasis (c : ClosureOperator (Finset α)) : Finset (Forward.Rule α) := by
  classical
  exact (Finset.univ.filter (IsPseudoIntent c)).image (fun P => ⟨P, c P⟩)

theorem mem_canonicalBasis (c : ClosureOperator (Finset α)) (rule : Forward.Rule α) :
    rule ∈ canonicalBasis c ↔ IsPseudoIntent c rule.premise ∧ rule.conclusion = c rule.premise := by
  classical
  rcases rule with ⟨P, B⟩
  rw [canonicalBasis, Finset.mem_image]
  constructor
  · rintro ⟨Q, chosen, same⟩
    have premise : Q = P := congrArg Forward.Rule.premise same
    subst Q
    exact ⟨(Finset.mem_filter.mp chosen).2, (congrArg Forward.Rule.conclusion same).symm⟩
  · rintro ⟨pseudo, conclusion⟩
    change B = c P at conclusion
    subst B
    exact ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pseudo⟩, rfl⟩

/-- A model of the canonical basis is exactly a fixed point of the original closure. -/
theorem canonical_models_iff_closed (c : ClosureOperator (Finset α)) (X : Finset α) :
    Forward.Model (canonicalBasis c) X ↔ c.IsClosed X := by
  constructor
  · intro model
    apply c.isClosed_iff.mpr
    by_contra notClosed
    have forced {Q : Finset α} (pseudo : IsPseudoIntent c Q) (inside : Q ⊆ X) : c Q ⊆ X :=
      model ⟨Q, c Q⟩ ((mem_canonicalBasis c _).mpr ⟨pseudo, rfl⟩) inside
    have pseudoX : IsPseudoIntent c X := (isPseudoIntent_iff c X).mpr
      ⟨Ne.symm notClosed, fun _ proper pseudo => forced pseudo proper.subset⟩
    exact notClosed (le_antisymm (forced pseudoX (fun _ h => h)) (c.le_closure X))
  · intro closed rule present includes
    have conclusion := ((mem_canonicalBasis c rule).mp present).2
    rw [conclusion]
    exact c.closure_min includes closed

theorem canonical_saturation (c : ClosureOperator (Finset α)) (A : Finset α) :
    Forward.saturate (canonicalBasis c) A = c A := by
  apply le_antisymm
  · exact Forward.saturate_subset_of_model _ (c.le_closure A)
      ((canonical_models_iff_closed c (c A)).mpr (c.isClosed_closure A))
  · exact c.closure_min (Forward.subset_saturate _ _)
      ((canonical_models_iff_closed c _).mp (Forward.saturate_model _ _))

theorem canonical_closure (c : ClosureOperator (Finset α)) :
    Forward.closureOperator (canonicalBasis c) = c :=
  ClosureOperator.ext _ _ (canonical_saturation c)

/-- The premise of a deleted rule is a new model of the remaining rules. -/
theorem erase_rule_new_model (c : ClosureOperator (Finset α)) (rule : Forward.Rule α)
    (present : rule ∈ canonicalBasis c) :
    Forward.Model ((canonicalBasis c).erase rule) rule.premise ∧
      ¬ Forward.Model (canonicalBasis c) rule.premise := by
  rcases rule with ⟨P, B⟩
  obtain ⟨pseudo, conclusion⟩ := (mem_canonicalBasis c _).mp present
  change B = c P at conclusion
  subst B
  refine ⟨?_, fun model => ((isPseudoIntent_iff c P).mp pseudo).1
    (((canonical_models_iff_closed c P).mp model).closure_eq.symm)⟩
  rintro ⟨Q, D⟩ member includes
  obtain ⟨different, retained⟩ := Finset.mem_erase.mp member
  obtain ⟨pseudoQ, conclusionQ⟩ := (mem_canonicalBasis c _).mp retained
  change D = c Q at conclusionQ
  subst D
  have neq : Q ≠ P := by
    intro same
    subst Q
    exact different rfl
  have proper : Q ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨includes, neq⟩
  exact ((isPseudoIntent_iff c P).mp pseudo).2 Q proper pseudoQ

end MathLibrary.Combinatorics.AttributeClosure.PseudoIntents
