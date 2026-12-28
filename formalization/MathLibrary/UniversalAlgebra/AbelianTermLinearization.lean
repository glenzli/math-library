import MathLibrary.UniversalAlgebra.PrimePowerCongruences
import MathLibrary.UniversalAlgebra.HSPPreservation
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.Group.Finsupp

namespace MathLibrary.UniversalAlgebra.AbelianTermLinearization

open FirstOrder PrimePowerCongruences HSPPreservation
universe x u v
attribute [local instance] additiveStructure

/-- Math Workspace anchor: h-b53d0f37c8c456c5 additiveHom. -/
def additiveHom {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : A →[additiveLanguage] B where
  toFun := f
  map_fun' := by
    intro n s q
    cases s with
    | zero => exact map_zero f
    | add => exact map_add f _ _
    | neg => exact map_neg f _
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-b53d0f37c8c456c5 coefficientTerm. -/
noncomputable def coefficientTerm {X : Type x} (t : additiveLanguage.Term X) : X →₀ ℤ :=
  t.realize (fun i => Finsupp.single i 1)

/-- Math Workspace anchor: h-b53d0f37c8c456c5 coefficient_term_var. -/
theorem coefficient_term_var {X : Type x} (i : X) :
    coefficientTerm (.var i) = Finsupp.single i 1 := rfl

/-- Math Workspace anchor: h-b53d0f37c8c456c5 coefficient_term_zero. -/
theorem coefficient_term_zero {X : Type x} (q : Fin 0 → additiveLanguage.Term X) :
    coefficientTerm (.func AdditiveSymbol.zero q) = 0 := rfl

/-- Math Workspace anchor: h-b53d0f37c8c456c5 coefficient_term_add. -/
theorem coefficient_term_add {X : Type x} (q : Fin 2 → additiveLanguage.Term X) :
    coefficientTerm (.func AdditiveSymbol.add q) = coefficientTerm (q 0) + coefficientTerm (q 1) := rfl

/-- Math Workspace anchor: h-b53d0f37c8c456c5 coefficient_term_neg. -/
theorem coefficient_term_neg {X : Type x} (q : Fin 1 → additiveLanguage.Term X) :
    coefficientTerm (.func AdditiveSymbol.neg q) = -coefficientTerm (q 0) := rfl

/-- Math Workspace anchor: h-b53d0f37c8c456c5 finiteLinearEvaluation. -/
noncomputable def finiteLinearEvaluation {X : Type x} {A : Type u} [AddCommGroup A]
    (q : X → A) : (X →₀ ℤ) →+ A :=
  Finsupp.liftAddHom fun i => (smulAddHom ℤ A).flip (q i)

/-- Math Workspace anchor: h-b53d0f37c8c456c5 finite_linear_evaluation_apply. -/
theorem finite_linear_evaluation_apply {X : Type x} {A : Type u} [AddCommGroup A]
    (q : X → A) (c : X →₀ ℤ) : finiteLinearEvaluation q c = c.sum (fun i n => n • q i) := rfl

/-- Math Workspace anchor: h-b53d0f37c8c456c5 finite_linear_evaluation_single. -/
theorem finite_linear_evaluation_single {X : Type x} {A : Type u} [AddCommGroup A]
    (q : X → A) (i : X) (n : ℤ) :
    finiteLinearEvaluation q (Finsupp.single i n) = n • q i := by
  unfold finiteLinearEvaluation
  rw [Finsupp.liftAddHom_apply_single]
  rfl

/-- Math Workspace anchor: h-b53d0f37c8c456c5 term_realize_eq_linear_evaluation. -/
theorem term_realize_eq_linear_evaluation {X : Type x} {A : Type u} [AddCommGroup A]
    (t : additiveLanguage.Term X) (q : X → A) :
    t.realize q = finiteLinearEvaluation q (coefficientTerm t) := by
  let f := additiveHom (finiteLinearEvaluation q)
  have he : f ∘ (fun i => Finsupp.single i (1 : ℤ)) = q := by
    funext i
    change finiteLinearEvaluation q (Finsupp.single i 1) = q i
    rw [finite_linear_evaluation_single,one_zsmul]
  have hs := Language.HomClass.realize_term f (t:=t) (v:=fun i => Finsupp.single i 1)
  rw [he] at hs
  exact hs

/-- Math Workspace anchor: h-b53d0f37c8c456c5 term_realize_eq_integer_combination. -/
theorem term_realize_eq_integer_combination {X : Type x} {A : Type u} [AddCommGroup A]
    (t : additiveLanguage.Term X) (q : X → A) :
    t.realize q = (coefficientTerm t).sum (fun i n => n • q i) := by
  rw [term_realize_eq_linear_evaluation,finite_linear_evaluation_apply]

/-- Math Workspace anchor: h-b53d0f37c8c456c5 integerProbe. -/
noncomputable def integerProbe {X : Type x} (i : X) (j : X) : ℤ :=
  Finsupp.single j 1 i

/-- Math Workspace anchor: h-b53d0f37c8c456c5 integer_probe_eq. -/
theorem integer_probe_eq {X : Type x} (i : X) : integerProbe i i = 1 := by
  simp [integerProbe]

/-- Math Workspace anchor: h-b53d0f37c8c456c5 integer_probe_ne. -/
theorem integer_probe_ne {X : Type x} {i j : X} (h : i ≠ j) : integerProbe i j = 0 := by
  classical
  simp [integerProbe,h]

/-- Math Workspace anchor: h-b53d0f37c8c456c5 integer_probe_extracts_coefficient. -/
theorem integer_probe_extracts_coefficient {X : Type x} (t : additiveLanguage.Term X) (i : X) :
    t.realize (integerProbe i) = coefficientTerm t i := by
  let f := additiveHom (Finsupp.applyAddHom i : (X →₀ ℤ) →+ ℤ)
  exact Language.HomClass.realize_term f (t:=t) (v:=fun j => Finsupp.single j 1)

/-- Math Workspace anchor: h-b53d0f37c8c456c5 integer_identity_iff_equal_coefficients. -/
theorem integer_identity_iff_equal_coefficients {X : Type x} (s t : additiveLanguage.Term X) :
    IdentityHolds s t ℤ ↔ coefficientTerm s = coefficientTerm t := by
  constructor
  · intro h
    ext i
    rw [← integer_probe_extracts_coefficient s i,← integer_probe_extracts_coefficient t i]
    exact h (integerProbe i)
  · intro h q
    rw [term_realize_eq_linear_evaluation,term_realize_eq_linear_evaluation,h]

/-- Math Workspace anchor: h-b53d0f37c8c456c5 integer_identity_transfers. -/
theorem integer_identity_transfers {X : Type x} {A : Type u} [AddCommGroup A]
    (s t : additiveLanguage.Term X) (h : IdentityHolds s t ℤ) : IdentityHolds s t A := by
  intro q
  rw [term_realize_eq_linear_evaluation,term_realize_eq_linear_evaluation,
    (integer_identity_iff_equal_coefficients s t).1 h]

/-- Math Workspace anchor: h-b53d0f37c8c456c5 integer_identity_iff_all_abelian_groups. -/
theorem integer_identity_iff_all_abelian_groups {X : Type x} (s t : additiveLanguage.Term X) :
    IdentityHolds s t ℤ ↔ ∀ (A : Type) [AddCommGroup A], IdentityHolds s t A :=
  ⟨fun h A _ => integer_identity_transfers (A:=A) s t h,fun h => h ℤ⟩

/-- Math Workspace anchor: h-b53d0f37c8c456c5 finitelySupportedEmbedding. -/
noncomputable def finitelySupportedEmbedding (X : Type x) :
    (X →₀ ℤ) ↪[additiveLanguage] (X → ℤ) where
  toFun := Finsupp.coeFnAddHom
  inj' := DFunLike.coe_injective
  map_fun' := by
    intro n s q
    cases s with
    | zero => exact map_zero Finsupp.coeFnAddHom
    | add => exact map_add Finsupp.coeFnAddHom _ _
    | neg => exact map_neg Finsupp.coeFnAddHom _
  map_rel' := fun r _ => Empty.elim r

/-- Math Workspace anchor: h-b53d0f37c8c456c5 finitely_supported_embedding_apply. -/
theorem finitely_supported_embedding_apply {X : Type x} (c : X →₀ ℤ) (i : X) :
    finitelySupportedEmbedding X c i = c i := rfl

/-- Math Workspace anchor: h-b53d0f37c8c456c5 finitelySupportedSubstructure. -/
noncomputable def finitelySupportedSubstructure (X : Type x) :
    additiveLanguage.Substructure (X → ℤ) :=
  (finitelySupportedEmbedding X).toHom.range

/-- Math Workspace anchor: h-b53d0f37c8c456c5 finite_support_substructure_iff. -/
theorem finite_support_substructure_iff {X : Type x} (f : X → ℤ) :
    f ∈ finitelySupportedSubstructure X ↔ (Function.support f).Finite := by
  constructor
  · rintro ⟨c,rfl⟩
    exact c.hasFiniteSupport
  · intro hf
    refine ⟨Finsupp.ofSupportFinite f hf,?_⟩
    exact Finsupp.ofSupportFinite_coe (f:=f) (hf:=hf)

/-- Math Workspace anchor: h-b53d0f37c8c456c5 finitely_supported_substructure_nonempty. -/
theorem finitely_supported_substructure_nonempty (X : Type x) :
    Nonempty (finitelySupportedSubstructure X) :=
  ⟨⟨finitelySupportedEmbedding X 0, ⟨0,rfl⟩⟩⟩

/-- Math Workspace anchor: h-b53d0f37c8c456c5 finitelySupportedEquiv. -/
noncomputable def finitelySupportedEquiv (X : Type x) :
    (X →₀ ℤ) ≃[additiveLanguage] finitelySupportedSubstructure X :=
  (finitelySupportedEmbedding X).equivRange

/-- Math Workspace anchor: h-b53d0f37c8c456c5 finiteSupportSurjection. -/
noncomputable def finiteSupportSurjection (A : Type u) [AddCommGroup A] :
    finitelySupportedSubstructure A →[additiveLanguage] A :=
  (additiveHom (finiteLinearEvaluation (id : A → A))).comp (finitelySupportedEquiv A).symm.toHom

/-- Math Workspace anchor: h-b53d0f37c8c456c5 finite_support_surjection_apply_finsupp. -/
theorem finite_support_surjection_apply_finsupp {A : Type u} [AddCommGroup A] (c : A →₀ ℤ) :
    finiteSupportSurjection A (finitelySupportedEquiv A c) = c.sum (fun a n => n • a) := by
  unfold finiteSupportSurjection
  rw [Language.Hom.comp_apply]
  change finiteLinearEvaluation (id : A → A) ((finitelySupportedEquiv A).symm (finitelySupportedEquiv A c)) = _
  rw [Language.Equiv.symm_apply_apply,finite_linear_evaluation_apply]
  rfl

/-- Math Workspace anchor: h-b53d0f37c8c456c5 finite_support_surjection_on_single. -/
theorem finite_support_surjection_on_single {A : Type u} [AddCommGroup A] (a : A) :
    finiteSupportSurjection A (finitelySupportedEquiv A (Finsupp.single a 1)) = a := by
  unfold finiteSupportSurjection
  rw [Language.Hom.comp_apply]
  change finiteLinearEvaluation (id : A → A) ((finitelySupportedEquiv A).symm ((finitelySupportedEquiv A) (Finsupp.single a 1))) = a
  rw [Language.Equiv.symm_apply_apply]
  rw [finite_linear_evaluation_single,one_zsmul]
  rfl

/-- Math Workspace anchor: h-b53d0f37c8c456c5 finite_support_surjection_surjective. -/
theorem finite_support_surjection_surjective (A : Type u) [AddCommGroup A] :
    Function.Surjective (finiteSupportSurjection A) :=
  fun a => ⟨finitelySupportedEquiv A (Finsupp.single a 1),finite_support_surjection_on_single a⟩

/-- Math Workspace anchor: h-b53d0f37c8c456c5 abelian_group_is_image_of_subalgebra_of_integer_power. -/
theorem abelian_group_is_image_of_subalgebra_of_integer_power (A : Type u) [AddCommGroup A] :
    ∃ S : additiveLanguage.Substructure (A → ℤ), Nonempty S ∧
      ∃ f : S →[additiveLanguage] A, Function.Surjective f :=
  ⟨finitelySupportedSubstructure A,finitely_supported_substructure_nonempty A,
    finiteSupportSurjection A,finite_support_surjection_surjective A⟩

end MathLibrary.UniversalAlgebra.AbelianTermLinearization
