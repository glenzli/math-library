import MathLibrary.UniversalAlgebra.CompatibleQuotients
import MathLibrary.UniversalAlgebra.CompactCongruences

namespace MathLibrary.UniversalAlgebra

open FirstOrder

universe u v w

variable {L : Language.{u,v}} {A : Type w} [L.Structure A]

attribute [local instance] languageQuotientStructure

local notation "Con(" M ")" => AlgebraCongruence (interpretedFinitaryOperations L M)

/-- Math Workspace anchor: h-4591c33002b969f2 quotientCongruenceAscend. -/
noncomputable def quotientCongruenceAscend {θ : Setoid A} (hθ : IsLanguageCongruence L θ)
    (η : Con(Quotient θ)) : {C : Con(A) // θ ≤ C.val} := by
  let q := (Setoid.correspondence θ).symm η.val
  have hcompat : IsLanguageCongruence L q.val := by
    refine ⟨q.val.iseqv,?_⟩
    rintro n f ⟨g,rfl⟩ a b hab
    change η.val (Quotient.mk θ (Language.Structure.funMap g a))
      (Quotient.mk θ (Language.Structure.funMap g b))
    rw [← language_quotient_funMap_mk hθ,← language_quotient_funMap_mk hθ]
    exact η.property.compatible _ _ ⟨g,rfl⟩ _ _ hab
  exact ⟨⟨q.val,hcompat⟩,q.property⟩

/-- Math Workspace anchor: h-4591c33002b969f2 quotientCongruenceDescend. -/
noncomputable def quotientCongruenceDescend {θ : Setoid A} (hθ : IsLanguageCongruence L θ)
    (η : {C : Con(A) // θ ≤ C.val}) : Con(Quotient θ) := by
  let q := Setoid.correspondence θ ⟨η.val.val,η.property⟩
  refine ⟨q,⟨q.iseqv,?_⟩⟩
  rintro n f ⟨g,rfl⟩ a b hab
  let x : Fin n → A := fun i => (a i).out
  let y : Fin n → A := fun i => (b i).out
  have ha : a = fun i => Quotient.mk θ (x i) := funext fun i => (Quotient.out_eq (a i)).symm
  have hb : b = fun i => Quotient.mk θ (y i) := funext fun i => (Quotient.out_eq (b i)).symm
  rw [ha,hb] at hab
  rw [ha,hb]
  change q (Language.Structure.funMap g (fun i => Quotient.mk θ (x i)))
    (Language.Structure.funMap g (fun i => Quotient.mk θ (y i)))
  rw [language_quotient_funMap_mk hθ,language_quotient_funMap_mk hθ]
  change η.val.val (Language.Structure.funMap g x) (Language.Structure.funMap g y)
  exact η.val.property.compatible _ _ ⟨g,rfl⟩ _ _ hab

/-- Math Workspace anchor: h-4591c33002b969f2 quotientCongruenceCorrespondence. -/
noncomputable def quotientCongruenceCorrespondence {θ : Setoid A}
    (hθ : IsLanguageCongruence L θ) : Con(Quotient θ) ≃o {C : Con(A) // θ ≤ C.val} where
  toFun := quotientCongruenceAscend hθ
  invFun := quotientCongruenceDescend hθ
  left_inv η := by
    apply Subtype.ext
    change (Setoid.correspondence θ) ((Setoid.correspondence θ).symm η.val) = η.val
    exact (Setoid.correspondence θ).apply_symm_apply η.val
  right_inv η := by
    apply Subtype.ext
    apply Subtype.ext
    change ((Setoid.correspondence θ).symm ((Setoid.correspondence θ) ⟨η.val.val,η.property⟩)).val = η.val.val
    exact congrArg Subtype.val ((Setoid.correspondence θ).symm_apply_apply ⟨η.val.val,η.property⟩)
  map_rel_iff' := by
    intro η ζ
    change (Setoid.correspondence θ).symm η.val ≤ (Setoid.correspondence θ).symm ζ.val ↔ η.val ≤ ζ.val
    exact (Setoid.correspondence θ).symm.le_iff_le

/-- Math Workspace anchor: h-4591c33002b969f2 quotient_congruence_ascend_rel. -/
theorem quotient_congruence_ascend_rel {θ : Setoid A} (hθ : IsLanguageCongruence L θ)
    (η : Con(Quotient θ)) (a b : A) :
    (quotientCongruenceCorrespondence hθ η).val.val a b ↔ η.val (Quotient.mk θ a) (Quotient.mk θ b) :=
  Iff.rfl

/-- Math Workspace anchor: h-4591c33002b969f2 quotient_congruence_descend_rel. -/
theorem quotient_congruence_descend_rel {θ : Setoid A} (hθ : IsLanguageCongruence L θ)
    (η : {C : Con(A) // θ ≤ C.val}) (a b : A) :
    ((quotientCongruenceCorrespondence hθ).symm η).val (Quotient.mk θ a) (Quotient.mk θ b) ↔ η.val.val a b := by
  change (Setoid.correspondence θ ⟨η.val.val,η.property⟩) (Quotient.mk θ a) (Quotient.mk θ b) ↔ η.val.val a b
  rfl

/-- Math Workspace anchor: h-4591c33002b969f2 quotient_congruence_correspondence_bottom. -/
theorem quotient_congruence_correspondence_bottom {θ : Setoid A} (hθ : IsLanguageCongruence L θ) :
    (quotientCongruenceCorrespondence hθ (⊥ : Con(Quotient θ))).val.val = θ := by
  ext a b
  rw [quotient_congruence_ascend_rel,AlgebraCongruence.bot_rel_iff]
  exact ⟨Quotient.exact,Quotient.sound⟩

end MathLibrary.UniversalAlgebra
