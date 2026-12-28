import MathLibrary.UniversalAlgebra.BirkhoffSubdirect
import MathLibrary.UniversalAlgebra.SemanticFreeQuotient

namespace MathLibrary.UniversalAlgebra.ProductUniversalProperties

open FirstOrder SemanticFreeQuotient
attribute [local instance] coordinate_structure languageQuotientStructure
universe u v a b i

section Projections

variable {L : Language.{u,v}} {I : Type i} {B : I → Type b}
variable [∀ j, L.Structure (B j)]

/-- Math Workspace anchor: h-d964ad5e67a05557 algebraProjection. -/
def algebraProjection (j : I) : (∀ j,B j) →[L] B j :=
  productCoordinateHom (Language.Hom.id L (∀ j,B j)) j

/-- Math Workspace anchor: h-d964ad5e67a05557 algebra_projection_apply. -/
theorem algebra_projection_apply (j : I) (x : ∀ j,B j) :
    algebraProjection (L:=L) j x = x j := rfl

/-- Math Workspace anchor: h-d964ad5e67a05557 algebra_product_nonempty. -/
theorem algebra_product_nonempty (hB : ∀ j, Nonempty (B j)) : Nonempty (∀ j,B j) :=
  ⟨fun j => Classical.choice (hB j)⟩

/-- Math Workspace anchor: h-d964ad5e67a05557 algebra_projection_surjective. -/
theorem algebra_projection_surjective (hB : ∀ j, Nonempty (B j)) (j : I) :
    Function.Surjective (algebraProjection (L:=L) (B:=B) j) := by
  classical
  intro x
  exact ⟨Function.update (fun k => Classical.choice (hB k)) j x,by
    rw [algebra_projection_apply,Function.update_self]⟩

/-- Math Workspace anchor: h-d964ad5e67a05557 algebra_projection_preserves_operation. -/
theorem algebra_projection_preserves_operation (j : I) {n : ℕ} (f : L.Functions n)
    (xs : Fin n → (∀ j,B j)) :
    algebraProjection (L:=L) j (Language.Structure.funMap f xs) =
      Language.Structure.funMap f (fun k => algebraProjection (L:=L) j (xs k)) :=
  (algebraProjection j).map_fun' f xs

end Projections

section Universal

variable {L : Language.{u,v}} {I : Type i} {A : Type a} [L.Structure A]
variable {B : I → Type b} [∀ j, L.Structure (B j)]

/-- Math Workspace anchor: h-55e3e0480bd372a8 product_hom_coordinate_comp. -/
theorem product_hom_coordinate_comp (h : A →[L] (∀ j,B j)) (j : I) :
    (algebraProjection (L:=L) j).comp h = productCoordinateHom h j := by
  ext x
  rfl

/-- Math Workspace anchor: h-55e3e0480bd372a8 product_family_hom_apply. -/
theorem product_family_hom_apply (f : ∀ j, A →[L] B j) (x : A) (j : I) :
    familyProductHom f x j = f j x := rfl

/-- Math Workspace anchor: h-55e3e0480bd372a8 product_hom_universal. -/
theorem product_hom_universal (f : ∀ j, A →[L] B j) :
    ∃! h : A →[L] (∀ j,B j), ∀ j, (algebraProjection (L:=L) j).comp h = f j := by
  refine ⟨familyProductHom f,?_,?_⟩
  · intro j
    ext x
    rfl
  · intro h hh
    apply Language.Hom.ext
    intro x
    funext j
    exact congrArg (fun g : A →[L] B j => g x) (hh j)

/-- Math Workspace anchor: h-55e3e0480bd372a8 product_empty_subsingleton. -/
theorem product_empty_subsingleton [IsEmpty I] : Subsingleton (∀ j,B j) :=
  ⟨fun _ _ => funext fun j => isEmptyElim j⟩

/-- Math Workspace anchor: h-55e3e0480bd372a8 product_empty_unique_hom. -/
theorem product_empty_unique_hom [IsEmpty I] :
    ∃! _h : A →[L] (∀ j,B j), True := by
  obtain ⟨h,_,hu⟩ := product_hom_universal (fun j : I => isEmptyElim j : ∀ j, A →[L] B j)
  exact ⟨h,trivial,fun k _ => hu k (fun j => isEmptyElim j)⟩

end Universal

section QuotientFamily

variable {L : Language.{u,v}} {A : Type a} [L.Structure A] {I : Type i}
local notation "ConA" => AlgebraCongruence (interpretedFinitaryOperations L A)

/-- Math Workspace anchor: h-eec49999e2e3b252 quotient_diagonal_class. -/
theorem quotient_diagonal_class (hL : L.IsAlgebraic) (C : I → ConA) (x : A) (j : I) :
    quotientFamilyMap hL C x j = Quotient.mk (C j).val x := rfl

/-- Math Workspace anchor: h-eec49999e2e3b252 quotient_diagonal_projection_comp. -/
theorem quotient_diagonal_projection_comp (hL : L.IsAlgebraic) (C : I → ConA) (j : I) :
    (algebraProjection (L:=L) j).comp (quotientFamilyMap hL C) =
      languageQuotientProjection hL (C j).property := by
  ext x
  rfl

/-- Math Workspace anchor: h-eec49999e2e3b252 quotient_diagonal_projection_full. -/
theorem quotient_diagonal_projection_full (hL : L.IsAlgebraic) (C : I → ConA) (j : I) :
    Function.Surjective ((algebraProjection (L:=L) j).comp (quotientFamilyMap hL C)) := by
  rw [product_hom_coordinate_comp]
  exact quotient_family_surjective_coordinate hL C j

/-- Math Workspace anchor: h-eec49999e2e3b252 quotient_diagonal_equal_iff. -/
theorem quotient_diagonal_equal_iff (hL : L.IsAlgebraic) (C : I → ConA) (x y : A) :
    quotientFamilyMap hL C x = quotientFamilyMap hL C y ↔ ∀ j,(C j).val.r x y := by
  constructor
  · intro h j
    exact Quotient.exact (congrFun h j)
  · intro h
    funext j
    exact Quotient.sound (h j)

/-- Math Workspace anchor: h-eec49999e2e3b252 quotient_diagonal_kernel_eq_inf. -/
theorem quotient_diagonal_kernel_eq_inf (hL : L.IsAlgebraic) (C : I → ConA) :
    languageHomKernel (quotientFamilyMap hL C) = sInf (Set.range C) := by
  apply Subtype.ext
  ext x y
  rw [AlgebraCongruence.sInf_rel_iff]
  change (quotientFamilyMap hL C x = quotientFamilyMap hL C y) ↔ _
  rw [quotient_diagonal_equal_iff]
  exact ⟨fun h D ⟨j,hj⟩ => hj ▸ h j,fun h j => h _ ⟨j,rfl⟩⟩

/-- Math Workspace anchor: h-eec49999e2e3b252 quotient_diagonal_empty_kernel. -/
theorem quotient_diagonal_empty_kernel [IsEmpty I] (hL : L.IsAlgebraic) (C : I → ConA) :
    languageHomKernel (quotientFamilyMap hL C) = ⊤ := by
  rw [quotient_diagonal_kernel_eq_inf]
  simp

end QuotientFamily

section Subdirect

variable {L : Language.{u,v}} {A : Type a} [L.Structure A] {I : Type i}
variable {B : I → Type b} [∀ j,L.Structure (B j)]

/-- Math Workspace anchor: h-adcdf82ba084f91d SubdirectProductHom. -/
def SubdirectProductHom (f : A →[L] (∀ j,B j)) : Prop :=
  Function.Injective f ∧ ∀ j,Function.Surjective (productCoordinateHom f j)

local notation "ConA" => AlgebraCongruence (interpretedFinitaryOperations L A)

/-- Math Workspace anchor: h-adcdf82ba084f91d quotient_diagonal_subdirect_iff. -/
theorem quotient_diagonal_subdirect_iff (hL : L.IsAlgebraic) (C : I → ConA) :
    SubdirectProductHom (quotientFamilyMap hL C) ↔ sInf (Set.range C) = ⊥ := by
  constructor
  · intro h
    rw [← quotient_diagonal_kernel_eq_inf hL C]
    exact (language_hom_kernel_bottom_iff_injective _).2 h.1
  · intro h
    refine ⟨?_,quotient_family_surjective_coordinate hL C⟩
    apply (language_hom_kernel_bottom_iff_injective _).1
    rwa [quotient_diagonal_kernel_eq_inf]

/-- Math Workspace anchor: h-adcdf82ba084f91d quotient_diagonal_range_nonempty. -/
theorem quotient_diagonal_range_nonempty [Nonempty A] (hL : L.IsAlgebraic) (C : I → ConA) :
    Nonempty (quotientFamilyMap hL C).range :=
  ⟨⟨quotientFamilyMap hL C (Classical.choice inferInstance),
    (quotientFamilyMap hL C).mem_range_self _⟩⟩

/-- Math Workspace anchor: h-adcdf82ba084f91d quotientDiagonalRangeEquiv. -/
noncomputable def quotientDiagonalRangeEquiv (hL : L.IsAlgebraic) (C : I → ConA)
    (h : sInf (Set.range C) = ⊥) : A ≃[L] (quotientFamilyMap hL C).range := by
  let f := quotientFamilyMap hL C
  apply algebraHomEquivOfBijective hL (evaluationRangeHom f)
  constructor
  · intro x y he
    exact ((quotient_diagonal_subdirect_iff hL C).2 h).1 (congrArg Subtype.val he)
  · intro z
    obtain ⟨x,hx⟩ := z.property
    exact ⟨x,Subtype.ext hx⟩

/-- Math Workspace anchor: h-adcdf82ba084f91d quotient_diagonal_range_equiv_apply. -/
theorem quotient_diagonal_range_equiv_apply (hL : L.IsAlgebraic) (C : I → ConA)
    (h : sInf (Set.range C) = ⊥) (x : A) :
    (quotientDiagonalRangeEquiv hL C h x).val = quotientFamilyMap hL C x := rfl

/-- Math Workspace anchor: h-adcdf82ba084f91d quotient_diagonal_single_subdirect_iff. -/
theorem quotient_diagonal_single_subdirect_iff (hL : L.IsAlgebraic) (C : Unit → ConA) :
    SubdirectProductHom (quotientFamilyMap hL C) ↔ C () = ⊥ := by
  rw [quotient_diagonal_subdirect_iff]
  have h : Set.range C = {C ()} := by
    ext c
    constructor
    · rintro ⟨⟨⟩,rfl⟩
      rfl
    · rintro rfl
      exact ⟨(),rfl⟩
  rw [h,sInf_singleton]

/-- Math Workspace anchor: h-adcdf82ba084f91d quotient_diagonal_empty_subdirect_iff. -/
theorem quotient_diagonal_empty_subdirect_iff [IsEmpty I] (hL : L.IsAlgebraic) (C : I → ConA) :
    SubdirectProductHom (quotientFamilyMap hL C) ↔ Subsingleton A := by
  constructor
  · intro h
    exact ⟨fun x y => h.1 (funext fun j => isEmptyElim j)⟩
  · intro h
    exact ⟨by intro x y _; exact h.elim x y,fun j => isEmptyElim j⟩

end Subdirect

end MathLibrary.UniversalAlgebra.ProductUniversalProperties
