import MathLibrary.ModelTheory.LosTarskiPreservation

/-!
# Universal axioms for a class closed under induced substructures

The universal consequences suffice for the whole theory. Compactness of the
existential diagram supplies an embedding into a model once each individual
universal consequence is satisfied.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v

variable {L : Language.{u,v}}

/-- All universally quantified sentences entailed by the original theory. -/
def universalConsequences (T : L.Theory) : L.Theory :=
  {φ | φ.IsUniversal ∧ T ⊨ᵇ φ}

instance (T : L.Theory) : (universalConsequences T).IsUniversal :=
  ⟨fun {_} membership => membership.1⟩

/-- A class of nonempty models is closed under substructures if it is closed
under the source of every language embedding into a model. -/
def ModelsClosedUnderSubstructures (T : L.Theory) : Prop :=
  ∀ {A B : Type (max u v)} [L.Structure A] [L.Structure B] [Nonempty A] [Nonempty B],
    (A ↪[L] B) → B ⊨ T → A ⊨ T

private theorem theory_with_existential_facts_has_model
    {T : L.Theory} {A : Type (max u v)} [L.Structure A] [Nonempty A]
    (model : A ⊨ universalConsequences T) :
    (T ∪ {η : L.Sentence | η.IsExistential ∧ A ⊨ η}).IsSatisfiable := by
  classical
  let E := {η : L.Sentence | η.IsExistential ∧ A ⊨ η}
  change (T ∪ E).IsSatisfiable
  by_contra failed
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable, Theory.IsFinitelySatisfiable] at failed
  push Not at failed
  obtain ⟨Δ,subset,inconsistent⟩ := failed
  let Γ := Δ.filter (· ∈ E)
  obtain ⟨witnesses, ex, explains⟩ :=
    existential_finite_conjunction_equivalent Γ (fun η belongs => (Finset.mem_filter.mp belongs).2.1)
  obtain ⟨φ, universal, negates⟩ := existential_negation_has_universal_form ex
  have consequence : T ⊨ᵇ φ := Theory.models_sentence_iff.mpr (fun B => by
    apply (negates B default default).mpr
    intro witnessesTrue
    have all := (explains B default).mp witnessesTrue
    haveI : B ⊨ (Δ : L.Theory) := by
      constructor
      intro η hη
      rcases subset hη with existing | localTruth
      · exact B.is_model.realize_of_mem η existing
      · exact all η (Finset.mem_filter.mpr ⟨hη,localTruth⟩)
    exact inconsistent (Theory.Model.isSatisfiable B))
  have falseInA : ¬ witnesses.Realize (default : Empty → A) :=
    (negates A default default).mp (model.realize_of_mem φ ⟨universal,consequence⟩)
  exact falseInA ((explains A default).mpr (fun η belongs => (Finset.mem_filter.mp belongs).2.2))

/-- Math Workspace anchor: h-9f082899b88c4271 (对子结构封闭的理论).
For a class of nonempty models closed under substructures, the universal consequences
entail each sentence of the original theory. The original theory entails
every universal consequence. -/
theorem universal_consequences_axiomatize_of_substructure_closed (T : L.Theory)
    (closed : ModelsClosedUnderSubstructures T) :
    (universalConsequences T).IsUniversal ∧
      (∀ φ ∈ T, universalConsequences T ⊨ᵇ φ) ∧
      ∀ φ ∈ universalConsequences T, T ⊨ᵇ φ := by
  refine ⟨inferInstance, ?_, fun _ member => member.2⟩
  intro φ φMem
  apply Theory.models_sentence_iff.mpr
  intro A
  obtain ⟨B⟩ := theory_with_existential_facts_has_model A.is_model
  have facts : ExistentialFactsIncluded (L := L) (default : Empty → A) (default : Empty → B) := by
    intro η isEx holds
    exact B.is_model.realize_of_mem η (Or.inr ⟨isEx,holds⟩)
  obtain ⟨Ext,e,j,_⟩ := embedding_into_elementary_extension_of_existential_facts facts
  have Bmodel : B ⊨ T := B.is_model.mono Set.subset_union_left
  have ExtModel : Ext ⊨ T := (j.theory_model_iff T).mp Bmodel
  letI : Nonempty Ext := ⟨j (Classical.choice (inferInstance : Nonempty B))⟩
  exact (closed e ExtModel).realize_of_mem _ φMem

end MathLibrary.ModelTheory
