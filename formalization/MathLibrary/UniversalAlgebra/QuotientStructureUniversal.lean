import MathLibrary.UniversalAlgebra.CompatibleQuotients

namespace MathLibrary.UniversalAlgebra.QuotientStructureUniversal

open FirstOrder
universe u v a
variable {L : Language.{u,v}} {A : Type a} [L.Structure A]

/-- Math Workspace anchor: h-50af32366ce1eba3 QuotientOperationLaw. -/
def QuotientOperationLaw (r : Setoid A) (S : L.Structure (Quotient r)) : Prop :=
  ∀ n (f : L.Functions n) (x : Fin n → A),
    @Language.Structure.funMap L (Quotient r) S n f (fun j => Quotient.mk r (x j)) =
      Quotient.mk r (Language.Structure.funMap f x)

/-- Math Workspace anchor: h-50af32366ce1eba3 NaturalProjectionHom. -/
def NaturalProjectionHom (r : Setoid A) (S : L.Structure (Quotient r)) : Prop :=
  ∃ h : @Language.Hom L A (Quotient r) _ S,
    ∀ x : A, h x = Quotient.mk r x

/-- Math Workspace anchor: h-50af32366ce1eba3 quotient_operation_law_of_natural_hom. -/
theorem quotient_operation_law_of_natural_hom (r : Setoid A) (S : L.Structure (Quotient r))
    (h : NaturalProjectionHom r S) : QuotientOperationLaw r S := by
  letI := S
  obtain ⟨q,hq⟩ := h
  intro n f x
  have he := q.map_fun' f x
  change q (Language.Structure.funMap f x) =
    Language.Structure.funMap f (fun j => q (x j)) at he
  rw [hq] at he
  have hx : (fun j => q (x j)) = fun j => Quotient.mk r (x j) := funext fun j => hq (x j)
  rw [hx] at he
  exact he.symm

/-- Math Workspace anchor: h-50af32366ce1eba3 quotient_operation_law_implies_congruence. -/
theorem quotient_operation_law_implies_congruence (r : Setoid A) (S : L.Structure (Quotient r))
    (h : QuotientOperationLaw r S) : IsLanguageCongruence L r := by
  refine ⟨r.iseqv,?_⟩
  rintro n f ⟨g,rfl⟩ x y hxy
  apply Quotient.exact
  have he : (fun j => Quotient.mk r (x j)) = fun j => Quotient.mk r (y j) :=
    funext fun j => Quotient.sound (hxy j)
  rw [← h n g x, ← h n g y,he]

/-- Math Workspace anchor: h-50af32366ce1eba3 canonical_quotient_operation_law. -/
theorem canonical_quotient_operation_law (r : Setoid A) (hr : IsLanguageCongruence L r) :
    QuotientOperationLaw r (languageQuotientStructure (L:=L) r) :=
  fun _ f x => language_quotient_funMap_mk hr f x

/-- Math Workspace anchor: h-50af32366ce1eba3 natural_hom_iff_quotient_operation_law. -/
theorem natural_hom_iff_quotient_operation_law (hL : L.IsAlgebraic) (r : Setoid A)
    (S : L.Structure (Quotient r)) : NaturalProjectionHom r S ↔ QuotientOperationLaw r S := by
  constructor
  · exact quotient_operation_law_of_natural_hom r S
  · intro h
    letI := S
    let q : A →[L] Quotient r :=
      { toFun := Quotient.mk r
        map_fun' := fun f xs => (h _ f xs).symm
        map_rel' := fun r _ _ => (hL _).elim r }
    exact ⟨q,fun _ => rfl⟩

/-- Math Workspace anchor: h-50af32366ce1eba3 quotient_operation_formula_unique. -/
theorem quotient_operation_formula_unique (r : Setoid A)
    (S T : L.Structure (Quotient r)) (hS : QuotientOperationLaw r S) (hT : QuotientOperationLaw r T)
    {n : ℕ} (f : L.Functions n) (qs : Fin n → Quotient r) :
    @Language.Structure.funMap L (Quotient r) S n f qs =
      @Language.Structure.funMap L (Quotient r) T n f qs := by
  let x := fun j => (qs j).out
  have he : (fun j => Quotient.mk r (x j)) = qs := funext fun j => Quotient.out_eq (qs j)
  rw [← he,hS,hT]

/-- Math Workspace anchor: h-50af32366ce1eba3 quotient_structure_unique. -/
theorem quotient_structure_unique (hL : L.IsAlgebraic) (r : Setoid A)
    (S T : L.Structure (Quotient r)) (hS : QuotientOperationLaw r S) (hT : QuotientOperationLaw r T) :
    S = T := by
  have hf : @Language.Structure.funMap L (Quotient r) S =
      @Language.Structure.funMap L (Quotient r) T := by
    funext n f qs
    exact quotient_operation_formula_unique r S T hS hT f qs
  have hr : @Language.Structure.RelMap L (Quotient r) S =
      @Language.Structure.RelMap L (Quotient r) T := by
    funext n g qs
    exact (hL n).elim g
  cases S
  cases T
  congr

/-- Math Workspace anchor: h-50af32366ce1eba3 quotient_structure_exists_iff_congruence. -/
theorem quotient_structure_exists_iff_congruence (hL : L.IsAlgebraic) (r : Setoid A) :
    (∃ S : L.Structure (Quotient r), NaturalProjectionHom r S) ↔ IsLanguageCongruence L r := by
  constructor
  · rintro ⟨S,hS⟩
    exact quotient_operation_law_implies_congruence r S (quotient_operation_law_of_natural_hom r S hS)
  · intro hr
    exact ⟨languageQuotientStructure r,languageQuotientProjection hL hr,fun _ => rfl⟩

/-- Math Workspace anchor: h-50af32366ce1eba3 quotient_structure_exists_unique_iff_congruence. -/
theorem quotient_structure_exists_unique_iff_congruence (hL : L.IsAlgebraic) (r : Setoid A) :
    (∃! S : L.Structure (Quotient r), NaturalProjectionHom r S) ↔ IsLanguageCongruence L r := by
  constructor
  · rintro ⟨S,hS,_⟩
    exact (quotient_structure_exists_iff_congruence hL r).1 ⟨S,hS⟩
  · intro hr
    refine ⟨languageQuotientStructure r,⟨languageQuotientProjection hL hr,fun _ => rfl⟩,?_⟩
    intro S hS
    exact quotient_structure_unique hL r S (languageQuotientStructure r)
      (quotient_operation_law_of_natural_hom r S hS) (canonical_quotient_operation_law r hr)

/-- Math Workspace anchor: h-50af32366ce1eba3 natural_quotient_hom_surjective. -/
theorem natural_quotient_hom_surjective (r : Setoid A) (S : L.Structure (Quotient r))
    (h : @Language.Hom L A (Quotient r) _ S) (hh : ∀ x : A,h x = Quotient.mk r x) :
    Function.Surjective h := by
  intro y
  obtain ⟨x,rfl⟩ := Quotient.exists_rep y
  exact ⟨x,hh x⟩

end MathLibrary.UniversalAlgebra.QuotientStructureUniversal
