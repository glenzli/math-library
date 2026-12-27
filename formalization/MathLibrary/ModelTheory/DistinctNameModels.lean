import Mathlib.ModelTheory.Satisfiability

/-!
# Finite models of fragments of the distinct-name theory

The standard distinct-constants theory asserts injectivity of interpretation on
the selected names. Symmetric repetitions of an inequality have the same
models as the version that uses one inequality for each ordered pair i < j.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

private abbrev NumericNames := Language.empty[[ℕ]]
private abbrev distinctNumericNames : NumericNames.Theory :=
  Language.empty.distinctConstantsTheory (Set.univ : Set ℕ)

private theorem finiteFragment_has_finite_model (Γ : Finset NumericNames.Sentence)
    (hΓ : (Γ : NumericNames.Theory) ⊆ distinctNumericNames) :
    ∃ N : Theory.ModelType.{0,0,0} (Γ : NumericNames.Theory), Finite N := by
  classical
  choose endpoints permitted equation using fun φ : Γ => hΓ φ.property
  let namesUsed : Set ℕ := Set.range (fun φ : Γ => (endpoints φ).1) ∪
    Set.range (fun φ : Γ => (endpoints φ).2)
  have finiteNames : namesUsed.Finite := (Set.finite_range _).union (Set.finite_range _)
  letI : Fintype namesUsed := finiteNames.fintype
  let V := Option namesUsed
  letI : Language.empty.Structure V := Language.emptyStructure
  let value (i : ℕ) : V := if h : i ∈ namesUsed then some ⟨i,h⟩ else none
  letI : (constantsOn ℕ).Structure V := constantsOn.structure value
  have injectiveOn : Set.InjOn value namesUsed := by
    intro i hi j hj same
    have both : some (⟨i,hi⟩ : namesUsed) = some ⟨j,hj⟩ := by
      simpa only [value, dif_pos hi, dif_pos hj] using same
    exact congrArg Subtype.val (Option.some.inj both)
  have usedModel : V ⊨ Language.empty.distinctConstantsTheory namesUsed :=
    (Language.empty.model_distinctConstantsTheory namesUsed).mpr injectiveOn
  have subset_used : (Γ : NumericNames.Theory) ⊆ Language.empty.distinctConstantsTheory namesUsed := by
    intro φ hφ
    let i : Γ := ⟨φ,hφ⟩
    refine ⟨endpoints i, ⟨⟨Or.inl ⟨i,rfl⟩, Or.inr ⟨i,rfl⟩⟩, (permitted i).2⟩, equation i⟩
  letI : V ⊨ (Γ : NumericNames.Theory) := usedModel.mono subset_used
  exact ⟨Theory.ModelType.of _ V, inferInstanceAs (Finite (Option namesUsed))⟩

/-- Math Workspace anchor: h-2c5b5e191017c460 (Finite fragments of distinct names).
Every finite fragment admits a finite nonempty model. The entire theory has
a model by compactness and all of its models are infinite. -/
theorem distinct_numeric_names_compactness_example :
    (∀ Γ : Finset NumericNames.Sentence, (Γ : NumericNames.Theory) ⊆ distinctNumericNames →
      ∃ N : Theory.ModelType.{0,0,0} (Γ : NumericNames.Theory), Finite N) ∧
      distinctNumericNames.IsSatisfiable ∧
      ∀ {N : Type*} [NumericNames.Structure N], N ⊨ distinctNumericNames → Infinite N := by
  refine ⟨finiteFragment_has_finite_model, ?_, ?_⟩
  · apply Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
    intro Γ hΓ
    obtain ⟨N,_⟩ := finiteFragment_has_finite_model Γ hΓ
    exact ⟨N⟩
  · intro N _ model
    have injectiveOn := (Language.empty.model_distinctConstantsTheory (Set.univ : Set ℕ)).mp model
    exact Infinite.of_injective (fun i : ℕ => constantMap (L := NumericNames) (M := N)
      (Language.empty.con i)) (fun _ _ same => injectiveOn (Set.mem_univ _) (Set.mem_univ _) same)

end MathLibrary.ModelTheory
