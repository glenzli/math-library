import MathLibrary.ModelTheory.UniversalAxiomatization

/-!
# Embedding in a model through universal consequences

A finite fragment of existential truths can fail to extend to a model only
when its universal negation is a consequence of the theory. Compactness and
existential diagram transfer then give an embedding.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v

variable {L : Language.{u,v}}

private theorem finite_existential_fragment_compatible {T : L.Theory}
    {A : Type (max u v)} [L.Structure A] [Nonempty A]
    (universalModel : A ⊨ universalConsequences T) (Γ : Finset L.Sentence)
    (fragment : ∀ η ∈ Γ, η.IsExistential ∧ A ⊨ η) :
    (T ∪ (Γ : L.Theory)).IsSatisfiable := by
  classical
  by_contra unsatisfiable
  obtain ⟨conjunction, ex, expresses⟩ :=
    existential_finite_conjunction_equivalent Γ (fun η mem => (fragment η mem).1)
  obtain ⟨universal, all, negates⟩ := existential_negation_has_universal_form ex
  have consequence : T ⊨ᵇ universal := Theory.models_sentence_iff.mpr (fun B => by
    apply (negates B default default).mpr
    intro hasConjunction
    have each := (expresses B default).mp hasConjunction
    haveI : B ⊨ T ∪ (Γ : L.Theory) := by
      constructor
      intro η belongs
      rcases belongs with belongs | belongs
      · exact B.is_model.realize_of_mem η belongs
      · exact each η belongs
    exact unsatisfiable (Theory.Model.isSatisfiable B))
  have avoids : ¬ A ⊨ conjunction :=
    (negates A default default).mp (universalModel.realize_of_mem universal ⟨all, consequence⟩)
  exact avoids ((expresses A default).mpr (fun η mem => (fragment η mem).2))

private theorem existential_truths_extend_to_model {T : L.Theory}
    {A : Type (max u v)} [L.Structure A] [Nonempty A]
    (universalModel : A ⊨ universalConsequences T) :
    (T ∪ {η : L.Sentence | η.IsExistential ∧ A ⊨ η}).IsSatisfiable := by
  classical
  let E := {η : L.Sentence | η.IsExistential ∧ A ⊨ η}
  change (T ∪ E).IsSatisfiable
  apply Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
  intro Δ subset
  let Γ := Δ.filter (· ∈ E)
  have compatible : (T ∪ (Γ : L.Theory)).IsSatisfiable :=
    finite_existential_fragment_compatible universalModel Γ (fun η belongs =>
      (Finset.mem_filter.mp belongs).2)
  exact compatible.mono (by
    intro η inΔ
    rcases subset inΔ with inT | inE
    · exact Or.inl inT
    · exact Or.inr (Finset.mem_filter.mpr ⟨inΔ,inE⟩))

/-- Math Workspace anchor: h-f7e18804d40768f4 (全称后果判别嵌入).
A structure models the universal consequences exactly when it embeds in
a model of the theory. -/
theorem models_universal_consequences_iff_embeds (T : L.Theory)
    (A : Type (max u v)) [L.Structure A] [Nonempty A] :
    A ⊨ universalConsequences T ↔ ∃ B : Theory.ModelType.{u,v,max u v} T, Nonempty (A ↪[L] B) := by
  constructor
  · intro universalModel
    obtain ⟨B⟩ := existential_truths_extend_to_model universalModel
    have truths : ExistentialFactsIncluded (L := L) (default : Empty → A) (default : Empty → B) := by
      intro η isExistential holds
      exact B.is_model.realize_of_mem η (Or.inr ⟨isExistential, holds⟩)
    obtain ⟨C, e, j, _⟩ := embedding_into_elementary_extension_of_existential_facts truths
    have model : B ⊨ T := B.is_model.mono Set.subset_union_left
    letI : C ⊨ T := (j.theory_model_iff T).mp model
    letI : Nonempty C := ⟨j (Classical.choice (inferInstance : Nonempty B))⟩
    exact ⟨Theory.ModelType.of T (C : Type (max u v)), ⟨e⟩⟩
  · rintro ⟨B, ⟨e⟩⟩
    haveI : B ⊨ universalConsequences T :=
      ⟨fun σ belongs => belongs.2.realize_sentence B⟩
    exact Theory.IsUniversal.models_of_embedding e

/-- Each model of the first theory embeds in some model of the second. -/
def ModelsEmbed (S T : L.Theory) : Prop :=
  ∀ A : Theory.ModelType.{u,v,max u v} S, ∃ B : Theory.ModelType.{u,v,max u v} T, Nonempty (A ↪[L] B)

private theorem universalConsequences_subset_of_modelsEmbed {S T : L.Theory}
    (embeds : ModelsEmbed S T) : universalConsequences T ⊆ universalConsequences S := by
  rintro σ ⟨isUniversal, entails⟩
  refine ⟨isUniversal, Theory.models_sentence_iff.mpr fun A => ?_⟩
  have Auniv := (models_universal_consequences_iff_embeds T (A : Type (max u v))).mpr (embeds A)
  exact Auniv.realize_of_mem _ ⟨isUniversal, entails⟩

/-- Math Workspace anchor: h-f7e18804d40768f4 (全称后果判别嵌入). -/
theorem universalConsequences_eq_iff_mutual_embeddings (S T : L.Theory) :
    universalConsequences S = universalConsequences T ↔ ModelsEmbed S T ∧ ModelsEmbed T S := by
  constructor
  · intro eq
    refine ⟨?_, ?_⟩
    · intro A
      apply (models_universal_consequences_iff_embeds T (A : Type (max u v))).mp
      rw [← eq]
      exact ⟨fun σ belongs => belongs.2.realize_sentence A⟩
    · intro B
      apply (models_universal_consequences_iff_embeds S (B : Type (max u v))).mp
      rw [eq]
      exact ⟨fun σ belongs => belongs.2.realize_sentence B⟩
  · rintro ⟨st, ts⟩
    exact Set.Subset.antisymm (universalConsequences_subset_of_modelsEmbed ts)
      (universalConsequences_subset_of_modelsEmbed st)

end MathLibrary.ModelTheory
