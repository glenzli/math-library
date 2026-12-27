import MathLibrary.ModelTheory.ExistentialDiagrams
import MathLibrary.ModelTheory.ExistentialFormulaConnectives

/-!
# Łoś–Tarski preservation for formulas over a theory

Finite fragments of named theories turn preservation under embeddings into
an actual existential prenex formula. Negation gives the universal version.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v t w w'

variable {L : Language.{u,v}} {α : Type t}

/-- Truth of a formula survives every embedding between models of the given theory. -/
def PreservedByExtensions (T : L.Theory) (φ : L.Formula α) : Prop :=
  ∀ (A B : Theory.ModelType.{u,v,max u v t} T) (e : A ↪[L] B) (a : α → A),
    φ.Realize a → φ.Realize (e ∘ a)

/-- Truth of a formula in the larger model descends along every embedding of models. -/
def PreservedBySubstructures (T : L.Theory) (φ : L.Formula α) : Prop :=
  ∀ (A B : Theory.ModelType.{u,v,max u v t} T) (e : A ↪[L] B) (a : α → A),
    φ.Realize (e ∘ a) → φ.Realize a

private def existentialConsequences (T : L.Theory) (φ : L.Formula α) :
    Set (L.Formula α) :=
  {η | η.IsExistential ∧ T ⊨ᵇ φ.imp η}

private theorem realizable_named_theory_of_existential_consequences {T : L.Theory}
    {φ : L.Formula α} (B : Theory.ModelType.{u,v,max u v t} T) (b : α → B)
    (hasConsequences : ∀ η ∈ existentialConsequences T φ, η.Realize b) :
    let negative := {η : L.Formula α | η.IsExistential ∧ ¬ η.Realize b}
    (((L.lhomWithConstants α).onTheory T ∪ {Formula.equivSentence φ}) ∪
      ((fun η => (Formula.equivSentence η).not) '' negative)).IsSatisfiable := by
  classical
  let negative := {η : L.Formula α | η.IsExistential ∧ ¬ η.Realize b}
  let excludes (η : L.Formula α) := (Formula.equivSentence η).not
  let core := (L.lhomWithConstants α).onTheory T ∪ {Formula.equivSentence φ}
  let W := core ∪ excludes '' negative
  change W.IsSatisfiable
  by_contra impossible
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable, Theory.IsFinitelySatisfiable] at impossible
  push Not at impossible
  obtain ⟨Δ, contained, unsat⟩ := impossible
  let negPart := Δ.filter (· ∈ excludes '' negative)
  have preimage (p : negPart) : ∃ η ∈ negative, excludes η = p.val :=
    (Finset.mem_filter.mp p.property).2
  choose original falseAt below using preimage
  let Γ : Finset (L.Formula α) := Finset.univ.image original
  have each (η : L.Formula α) (h : η ∈ Γ) : η ∈ negative := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact falseAt p
  obtain ⟨θ, θ_ex, expresses⟩ := existential_finite_disjunction_equivalent Γ (fun η hη => (each η hη).1)
  have implies : T ⊨ᵇ φ.imp θ := Theory.models_formula_iff.mpr (fun M a =>
    Formula.realize_imp.mpr (fun hasφ => by
      apply (expresses M a).mpr
      by_contra negativeAll
      letI : (constantsOn α).Structure M := constantsOn.structure a
      haveI : M ⊨ (Δ : (L[[α]]).Theory) := by
        constructor
        intro sentence member
        rcases contained member with (old | given) | isNegative
        · have model : M ⊨ (L.lhomWithConstants α).onTheory T :=
            (LHom.onTheory_model _ _).mpr M.is_model
          exact model.realize_of_mem _ old
        · obtain rfl := Set.mem_singleton_iff.mp given
          exact (Formula.realize_equivSentence M _).mpr hasφ
        · let p : negPart := ⟨sentence,Finset.mem_filter.mpr ⟨member,isNegative⟩⟩
          have pos : original p ∈ Γ := Finset.mem_image_of_mem original (Finset.mem_univ p)
          have excluded : ¬ (original p).Realize a := fun realizes =>
            negativeAll ⟨original p,pos,realizes⟩
          have represents : (Formula.equivSentence (original p)).not = sentence := below p
          rw [← represents, Sentence.realize_not, Formula.realize_equivSentence]
          exact excluded
      exact (unsat (Theory.Model.isSatisfiable M)).elim))
  obtain ⟨η, inΓ, realized⟩ := (expresses B b).mp (hasConsequences θ ⟨θ_ex,implies⟩)
  exact (each η inΓ).2 realized

private theorem all_existential_consequences_imply_formula {T : L.Theory}
    {φ : L.Formula α} (preserved : PreservedByExtensions T φ)
    (B : Theory.ModelType.{u,v,max u v t} T) (b : α → B)
    (consequences : ∀ η ∈ existentialConsequences T φ, η.Realize b) : φ.Realize b := by
  let negative := {η : L.Formula α | η.IsExistential ∧ ¬ η.Realize b}
  let core := (L.lhomWithConstants α).onTheory T ∪ {Formula.equivSentence φ}
  let W := core ∪ ((fun η : L.Formula α => (Formula.equivSentence η).not) '' negative)
  have sat : W.IsSatisfiable := realizable_named_theory_of_existential_consequences B b consequences
  obtain ⟨NamedA⟩ := sat
  letI : L.Structure NamedA := (L.lhomWithConstants α).reduct NamedA
  letI : (L.lhomWithConstants α).IsExpansionOn NamedA := LHom.isExpansionOn_reduct _ _
  let a (i : α) : NamedA := L.con i
  haveI : NamedA ⊨ T := (LHom.onTheory_model _ _).mp
    (NamedA.is_model.mono (fun _ h => Or.inl (Or.inl h)))
  have sourceTruth : φ.Realize a := (Formula.realize_equivSentence NamedA φ).mp
    (NamedA.is_model.realize_of_mem _ (Or.inl (Or.inr rfl)))
  have incl : ExistentialFactsIncluded (L := L) a b := by
    intro η ηEx ηA
    by_contra ηNotB
    have excludes : NamedA ⊨ (Formula.equivSentence η).not :=
      NamedA.is_model.realize_of_mem _ (Or.inr ⟨η,⟨ηEx,ηNotB⟩,rfl⟩)
    exact (Sentence.realize_not _).mp excludes ((Formula.realize_equivSentence NamedA η).mpr ηA)
  obtain ⟨N,e,j,same⟩ := embedding_into_elementary_extension_of_existential_facts incl
  letI : Nonempty N := ⟨j (Classical.choice (inferInstance : Nonempty B))⟩
  haveI : N ⊨ T := (j.theory_model_iff T).mp B.is_model
  let A' := Theory.ModelType.of T NamedA
  let N' := Theory.ModelType.of T N
  have imageTruth : φ.Realize (e ∘ a) := preserved A' N' e a sourceTruth
  have eq : e ∘ a = j ∘ b := funext same
  rw [eq] at imageTruth
  exact (j.map_formula φ b).mp imageTruth

private theorem finite_consequences_imply_formula {T : L.Theory} {φ : L.Formula α}
    (preserved : PreservedByExtensions T φ) :
    ∃ Γ : Finset (L.Formula α), (∀ η ∈ Γ, η ∈ existentialConsequences T φ) ∧
      ∀ B : Theory.ModelType.{u,v,max u v t} T, ∀ b : α → B,
        (∀ η ∈ Γ, η.Realize b) → φ.Realize b := by
  classical
  let C := existentialConsequences T φ
  let Tn := (L.lhomWithConstants α).onTheory T
  let R := Tn ∪ Formula.equivSentence '' C
  have entails : R ⊨ᵇ Formula.equivSentence φ := Theory.models_sentence_iff.mpr (fun NamedB => by
    letI : L.Structure NamedB := (L.lhomWithConstants α).reduct NamedB
    letI : (L.lhomWithConstants α).IsExpansionOn NamedB := LHom.isExpansionOn_reduct _ _
    haveI : NamedB ⊨ T := (LHom.onTheory_model _ _).mp (NamedB.is_model.mono Set.subset_union_left)
    let B := Theory.ModelType.of T NamedB
    let b (i : α) : NamedB := L.con i
    exact (Formula.realize_equivSentence NamedB φ).mpr
      (all_existential_consequences_imply_formula preserved B b (fun η ηMem =>
        (Formula.realize_equivSentence NamedB η).mp
          (NamedB.is_model.realize_of_mem _ (Or.inr ⟨η,ηMem,rfl⟩)))))
  obtain ⟨Δ, subset, smallEntails⟩ := Theory.models_iff_finset_models.mp entails
  let part := Δ.filter (· ∈ Formula.equivSentence '' C)
  let Γ := part.image Formula.equivSentence.symm
  have finiteConsequences (η : L.Formula α) (inΓ : η ∈ Γ) : η ∈ C := by
    obtain ⟨σ,inPart,rfl⟩ := Finset.mem_image.mp inΓ
    obtain ⟨η,hη,rfl⟩ := (Finset.mem_filter.mp inPart).2
    simpa using hη
  refine ⟨Γ,finiteConsequences,fun B b truths => ?_⟩
  letI : (constantsOn α).Structure B := constantsOn.structure b
  have base : B ⊨ Tn := (LHom.onTheory_model _ _).mpr B.is_model
  haveI : B ⊨ (Δ : L[[α]].Theory) := by
    constructor
    intro σ mem
    rcases subset mem with old | ⟨η,hη,rfl⟩
    · exact base.realize_of_mem _ old
    · have inPart : Formula.equivSentence η ∈ part :=
        Finset.mem_filter.mpr ⟨mem,⟨η,hη,rfl⟩⟩
      have inΓ : η ∈ Γ := by
        simpa [Γ] using Finset.mem_image_of_mem (Formula.equivSentence (L := L)).symm inPart
      exact (Formula.realize_equivSentence B η).mpr (truths η inΓ)
  exact (Formula.realize_equivSentence B φ).mp (smallEntails.realize_sentence B)

/-- Math Workspace anchor: h-fe678c3045220eb5 (相对理论的保存定理).
A formula is preserved under extensions of models of T exactly when it is
equivalent modulo T to an existential prenex formula. -/
theorem los_tarski_extension_preservation (T : L.Theory) (φ : L.Formula α) :
    PreservedByExtensions T φ ↔ ∃ θ : L.Formula α, θ.IsExistential ∧ T ⊨ᵇ φ.iff θ := by
  constructor
  · intro preserved
    obtain ⟨Γ, consequences, sound⟩ := finite_consequences_imply_formula preserved
    obtain ⟨θ, θ_ex, hasAll⟩ := existential_finite_conjunction_equivalent Γ
      (fun η hη => (consequences η hη).1)
    refine ⟨θ,θ_ex, Theory.models_formula_iff.mpr fun M a => ?_⟩
    rw [Formula.realize_iff]
    exact ⟨fun hasφ => (hasAll M a).mpr fun η hη =>
      (Formula.realize_imp.mp ((consequences η hη).2.realize_formula M)) hasφ,
      fun hasθ => sound M a ((hasAll M a).mp hasθ)⟩
  · rintro ⟨θ,θ_ex,modulo⟩ A B e a truth
    have source : θ.Realize a := (Formula.realize_iff.mp (modulo.realize_formula A)).mp truth
    have lifted : θ.Realize (e ∘ a) := by
      have holds := θ_ex.realize_embedding e (v := a) (xs := default)
      rw [Unique.eq_default (e ∘ (default : Fin 0 → A))] at holds
      exact holds source
    exact (Formula.realize_iff.mp (modulo.realize_formula B)).mpr lifted

/-- Math Workspace anchor: h-fe678c3045220eb5 (相对理论的保存定理).
A formula is preserved by substructures of models of T exactly when it is
equivalent modulo T to a universal prenex formula. -/
theorem los_tarski_substructure_preservation (T : L.Theory) (φ : L.Formula α) :
    PreservedBySubstructures T φ ↔ ∃ θ : L.Formula α, θ.IsUniversal ∧ T ⊨ᵇ φ.iff θ := by
  classical
  constructor
  · intro preserved
    have dual : PreservedByExtensions T φ.not := by
      intro A B e a hn
      rw [Formula.realize_not] at hn ⊢
      exact fun h => hn (preserved A B e a h)
    obtain ⟨ψ, hψ, modulo⟩ := (los_tarski_extension_preservation T φ.not).mp dual
    obtain ⟨θ,hθ,negated⟩ := existential_negation_has_universal_form hψ
    refine ⟨θ,hθ,Theory.models_formula_iff.mpr fun M a => ?_⟩
    rw [Formula.realize_iff]
    have rewriteNot := Formula.realize_iff.mp (modulo.realize_formula M (v := a))
    rw [Formula.realize_not] at rewriteNot
    exact (not_not.symm.trans rewriteNot.not).trans (negated M a default).symm
  · rintro ⟨θ,hθ,modulo⟩ A B e a truth
    have large : θ.Realize (e ∘ a) := (Formula.realize_iff.mp (modulo.realize_formula B)).mp truth
    have small : θ.Realize a := by
      have descends := hθ.realize_embedding e (v := a) (xs := default)
      rw [Unique.eq_default (e ∘ (default : Fin 0 → A))] at descends
      exact descends large
    exact (Formula.realize_iff.mp (modulo.realize_formula A)).mpr small

/-- The extension criterion transports truth between models in arbitrary universes. -/
theorem PreservedByExtensions.realize_embedding {T : L.Theory} {φ : L.Formula α}
    (preserved : PreservedByExtensions T φ)
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    [Nonempty A] [Nonempty B] [A ⊨ T] [B ⊨ T]
    (e : A ↪[L] B) (a : α → A) (truth : φ.Realize a) : φ.Realize (e ∘ a) := by
  obtain ⟨θ, ex, modulo⟩ := (los_tarski_extension_preservation T φ).mp preserved
  have source : θ.Realize a := (Formula.realize_iff.mp (modulo.realize_formula A)).mp truth
  have lifted := ex.realize_embedding e (v := a) (xs := default)
  rw [Unique.eq_default (e ∘ (default : Fin 0 → A))] at lifted
  exact (Formula.realize_iff.mp (modulo.realize_formula B)).mpr (lifted source)

/-- The substructure criterion transports truth between models in arbitrary universes. -/
theorem PreservedBySubstructures.realize_embedding {T : L.Theory} {φ : L.Formula α}
    (preserved : PreservedBySubstructures T φ)
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    [Nonempty A] [Nonempty B] [A ⊨ T] [B ⊨ T]
    (e : A ↪[L] B) (a : α → A) (truth : φ.Realize (e ∘ a)) : φ.Realize a := by
  obtain ⟨θ, all, modulo⟩ := (los_tarski_substructure_preservation T φ).mp preserved
  have target : θ.Realize (e ∘ a) := (Formula.realize_iff.mp (modulo.realize_formula B)).mp truth
  have descends := all.realize_embedding e (v := a) (xs := default)
  rw [Unique.eq_default (e ∘ (default : Fin 0 → A))] at descends
  exact (Formula.realize_iff.mp (modulo.realize_formula A)).mpr (descends target)

end MathLibrary.ModelTheory
