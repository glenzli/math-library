import MathLibrary.UniversalAlgebra.SemanticFreeQuotient

namespace MathLibrary.UniversalAlgebra.SyntacticFreeQuotient

open FirstOrder HSPPreservation SemanticFreeQuotient
universe u v x y a
attribute [local instance] termAlgebraStructure languageQuotientStructure
variable {L : Language.{u,v}} {X : Type x} {Y : Type y}

/-- Math Workspace anchor: h-480d37c6f415787d FixedEquations. -/
abbrev FixedEquations (L : Language.{u,v}) (Y : Type y) :=
  Set (L.Term Y × L.Term Y)

/-- Math Workspace anchor: h-480d37c6f415787d ModelsFixedEquations. -/
def ModelsFixedEquations (E : FixedEquations L Y) (A : Type a) [L.Structure A] : Prop :=
  ∀ s t, (s,t) ∈ E → IdentityHolds s t A

/-- Math Workspace anchor: h-480d37c6f415787d term_nonempty_of_variables_or_constant. -/
theorem term_nonempty_of_variables_or_constant (h : Nonempty X ∨ Nonempty (L.Functions 0)) :
    Nonempty (L.Term X) := by
  rcases h with h|h
  · obtain ⟨j⟩ := h; exact ⟨.var j⟩
  · obtain ⟨c⟩ := h; exact ⟨.func c Fin.elim0⟩

/-- Math Workspace anchor: h-480d37c6f415787d term_subst_eq_evaluation_hom. -/
theorem term_subst_eq_evaluation_hom (s : L.Term Y) (σ : Y → L.Term X) :
    s.subst σ = termEvaluationHom σ s := by
  induction s with
  | var j => rfl
  | func f ts ih =>
    change Language.Term.func f (fun i => (ts i).subst σ) =
      Language.Term.func f (fun i => termEvaluationHom σ (ts i))
    rw [funext ih]

/-- Math Workspace anchor: h-480d37c6f415787d equationInstances. -/
def equationInstances (E : FixedEquations L Y) (X : Type x) (r t : L.Term X) : Prop :=
  ∃ s z : L.Term Y, (s,z) ∈ E ∧ ∃ σ : Y → L.Term X, r = s.subst σ ∧ t = z.subst σ

local notation "TermCon" X => AlgebraCongruence (interpretedFinitaryOperations L (L.Term X))

/-- Math Workspace anchor: h-480d37c6f415787d syntacticCongruence. -/
def syntacticCongruence (E : FixedEquations L Y) (X : Type x) : TermCon X :=
  AlgebraCongruence.generated _ (equationInstances E X)

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_congruence_le_iff. -/
theorem syntactic_congruence_le_iff (E : FixedEquations L Y) (C : TermCon X) :
    syntacticCongruence E X ≤ C ↔ ∀ s t, (s,t) ∈ E →
      ∀ σ : Y → L.Term X, C.val.r (s.subst σ) (t.subst σ) := by
  rw [syntacticCongruence,AlgebraCongruence.generated_le_iff]
  constructor
  · intro h s t hst σ
    exact h _ _ ⟨s,t,hst,σ,rfl,rfl⟩
  · intro h r t hr
    obtain ⟨s,z,hst,σ,rfl,rfl⟩ := hr
    exact h s z hst σ

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_congruence_contains_instances. -/
theorem syntactic_congruence_contains_instances (E : FixedEquations L Y)
    (s t : L.Term Y) (h : (s,t) ∈ E) (σ : Y → L.Term X) :
    (syntacticCongruence E X).val.r (s.subst σ) (t.subst σ) :=
  (syntactic_congruence_le_iff E (syntacticCongruence E X)).1 le_rfl s t h σ

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_congruence_is_least. -/
theorem syntactic_congruence_is_least (E : FixedEquations L Y) :
    IsLeast {C : TermCon X | ∀ s t, (s,t) ∈ E →
      ∀ σ : Y → L.Term X, C.val.r (s.subst σ) (t.subst σ)}
      (syntacticCongruence E X) := by
  exact ⟨syntactic_congruence_contains_instances E,fun C hC => (syntactic_congruence_le_iff E C).2 hC⟩

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_congruence_eq_intersection. -/
theorem syntactic_congruence_eq_intersection (E : FixedEquations L Y) :
    syntacticCongruence E X = sInf {C : TermCon X | ∀ s t, (s,t) ∈ E →
      ∀ σ : Y → L.Term X, C.val.r (s.subst σ) (t.subst σ)} := by
  apply le_antisymm
  · apply le_sInf
    intro C hC
    exact (syntactic_congruence_le_iff E C).2 hC
  · exact sInf_le (syntactic_congruence_is_least (X:=X) E).1

/-- Math Workspace anchor: h-480d37c6f415787d SyntacticFree. -/
abbrev SyntacticFree (E : FixedEquations L Y) (X : Type x) :=
  Quotient (syntacticCongruence E X).val

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_free_nonempty. -/
theorem syntactic_free_nonempty (E : FixedEquations L Y) [Nonempty (L.Term X)] :
    Nonempty (SyntacticFree E X) := by
  obtain ⟨t⟩ := ‹Nonempty (L.Term X)›
  exact ⟨Quotient.mk _ t⟩

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_free_nonempty_under_source_conditions. -/
theorem syntactic_free_nonempty_under_source_conditions (E : FixedEquations L Y)
    (h : Nonempty (L.Functions 0) ∨ (Nonempty X ∧ Nonempty Y)) :
    Nonempty (SyntacticFree E X) := by
  letI : Nonempty (L.Term X) := term_nonempty_of_variables_or_constant (h.elim Or.inr (fun h => Or.inl h.1))
  exact syntactic_free_nonempty E

/-- Math Workspace anchor: h-480d37c6f415787d syntacticProjection. -/
noncomputable def syntacticProjection (E : FixedEquations L Y) (hL : L.IsAlgebraic) (X : Type x) :
    L.Term X →[L] SyntacticFree E X :=
  languageQuotientProjection hL (syntacticCongruence E X).property

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_projection_on_term. -/
theorem syntactic_projection_on_term (E : FixedEquations L Y) (hL : L.IsAlgebraic) (t : L.Term X) :
    syntacticProjection E hL X t = Quotient.mk _ t := rfl

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_projection_surjective. -/
theorem syntactic_projection_surjective (E : FixedEquations L Y) (hL : L.IsAlgebraic) (X : Type x) :
    Function.Surjective (syntacticProjection E hL X) :=
  language_quotient_projection_surjective hL (syntacticCongruence E X).property

/-- Math Workspace anchor: h-480d37c6f415787d syntacticGenerator. -/
def syntacticGenerator (E : FixedEquations L Y) (j : X) : SyntacticFree E X :=
  Quotient.mk _ (.var j)

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_quotient_models. -/
theorem syntactic_quotient_models (E : FixedEquations L Y) (hL : L.IsAlgebraic) (X : Type x) :
    ModelsFixedEquations E (SyntacticFree E X) := by
  intro s t hst q
  let π := syntacticProjection E hL X
  let σ : Y → L.Term X := fun j => (q j).out
  have he : π ∘ σ = q := funext fun j => Quotient.out_eq (q j)
  have hs : s.realize q = π (s.subst σ) := by
    rw [term_subst_eq_evaluation_hom,← he,Language.HomClass.realize_term]
    rfl
  have ht : t.realize q = π (t.subst σ) := by
    rw [term_subst_eq_evaluation_hom,← he,Language.HomClass.realize_term]
    rfl
  rw [hs,ht]
  exact Quotient.sound (syntactic_congruence_contains_instances E s t hst σ)

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_congruence_le_evaluation_kernel. -/
theorem syntactic_congruence_le_evaluation_kernel (E : FixedEquations L Y)
    {A : Type a} [L.Structure A] (hA : ModelsFixedEquations E A) (q : X → A) :
    syntacticCongruence E X ≤ languageHomKernel (termEvaluationHom q) := by
  apply (syntactic_congruence_le_iff E _).2
  intro s t hst σ
  change (s.subst σ).realize q = (t.subst σ).realize q
  rw [Language.Term.realize_subst,Language.Term.realize_subst]
  exact hA s t hst _

/-- Math Workspace anchor: h-480d37c6f415787d syntacticExtension. -/
noncomputable def syntacticExtension (E : FixedEquations L Y)
    {A : Type a} [L.Structure A] (hA : ModelsFixedEquations E A) (q : X → A) :
    SyntacticFree E X →[L] A :=
  quotientFactorHom (syntacticCongruence E X) (termEvaluationHom q)
    (syntactic_congruence_le_evaluation_kernel E hA q)

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_extension_on_term. -/
theorem syntactic_extension_on_term (E : FixedEquations L Y)
    {A : Type a} [L.Structure A] (hA : ModelsFixedEquations E A) (q : X → A) (t : L.Term X) :
    syntacticExtension E hA q (Quotient.mk _ t) = t.realize q := rfl

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_extension_on_generator. -/
theorem syntactic_extension_on_generator (E : FixedEquations L Y)
    {A : Type a} [L.Structure A] (hA : ModelsFixedEquations E A) (q : X → A) (j : X) :
    syntacticExtension E hA q (syntacticGenerator E j) = q j := rfl

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_extension_unique. -/
theorem syntactic_extension_unique (E : FixedEquations L Y) (hL : L.IsAlgebraic)
    {A : Type a} [L.Structure A] (hA : ModelsFixedEquations E A) (q : X → A)
    (f : SyntacticFree E X →[L] A) (hf : ∀ j, f (syntacticGenerator E j) = q j) :
    f = syntacticExtension E hA q := by
  have he : f.comp (syntacticProjection E hL X) = termEvaluationHom q :=
    term_hom_eq_of_generators _ _ hf
  ext z
  obtain ⟨t,rfl⟩ := Quotient.exists_rep z
  exact congrArg (fun g : L.Term X →[L] A => g t) he

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_free_universal. -/
theorem syntactic_free_universal (E : FixedEquations L Y) (hL : L.IsAlgebraic)
    {A : Type a} [L.Structure A] (hA : ModelsFixedEquations E A) (q : X → A) :
    ∃! f : SyntacticFree E X →[L] A, ∀ j, f (syntacticGenerator E j) = q j :=
  ⟨syntacticExtension E hA q,syntactic_extension_on_generator E hA q,
    fun f hf => syntactic_extension_unique E hL hA q f hf⟩

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_congruence_sound. -/
theorem syntactic_congruence_sound (E : FixedEquations L Y) {A : Type a} [L.Structure A]
    (hA : ModelsFixedEquations E A) {r t : L.Term X}
    (hrt : (syntacticCongruence E X).val.r r t) : IdentityHolds r t A := by
  intro q
  exact (AlgebraCongruence.le_iff _).1
    (syntactic_congruence_le_evaluation_kernel E hA q) _ _ hrt

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_generator_evaluation. -/
theorem syntactic_generator_evaluation (E : FixedEquations L Y) (hL : L.IsAlgebraic) (t : L.Term X) :
    t.realize (syntacticGenerator E) = Quotient.mk (syntacticCongruence E X).val t := by
  have he : termEvaluationHom (syntacticGenerator (X:=X) E) = syntacticProjection E hL X :=
    term_hom_eq_of_generators _ _ (fun _ => rfl)
  exact congrArg (fun g : L.Term X →[L] SyntacticFree E X => g t) he

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_congruence_complete. -/
theorem syntactic_congruence_complete (E : FixedEquations L Y) (hL : L.IsAlgebraic)
    [Nonempty (L.Term X)] (r t : L.Term X)
    (h : ∀ (A : Type (max u x)) [L.Structure A] [Nonempty A],
      ModelsFixedEquations E A → IdentityHolds r t A) :
    (syntacticCongruence E X).val.r r t := by
  letI : Nonempty (SyntacticFree E X) := syntactic_free_nonempty E
  have he := h (SyntacticFree E X) (syntactic_quotient_models E hL X) (syntacticGenerator E)
  rw [syntactic_generator_evaluation E hL r,syntactic_generator_evaluation E hL t] at he
  exact Quotient.exact he

/-- Math Workspace anchor: h-480d37c6f415787d syntactic_free_classes_eq_iff_all_models. -/
theorem syntactic_free_classes_eq_iff_all_models (E : FixedEquations L Y) (hL : L.IsAlgebraic)
    [Nonempty (L.Term X)] (r t : L.Term X) :
    Quotient.mk (syntacticCongruence E X).val r = Quotient.mk _ t ↔
      ∀ (A : Type (max u x)) [L.Structure A] [Nonempty A],
        ModelsFixedEquations E A → IdentityHolds r t A := by
  constructor
  · intro h A _ _ hA
    exact syntactic_congruence_sound E hA (Quotient.exact h)
  · intro h
    exact Quotient.sound (syntactic_congruence_complete E hL r t h)

end MathLibrary.UniversalAlgebra.SyntacticFreeQuotient
