import MathLibrary.SheafTheory.InjectiveSkyscraperPresentations
import MathLibrary.SheafTheory.OpenExtensionByZeroAdjunction
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-! # Global sections and higher cohomology of abelian sheaves -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

universe u

noncomputable section

local instance (X : TopCat.{u}) : EnoughInjectives (X.Sheaf AddCommGrpCat.{u}) :=
  abelianSheavesEnoughInjectives X

/-- Global sections of an abelian sheaf are its sections on the whole space.

Math Workspace anchor: h-7563e333283887b9 -/
abbrev abelianSheafGlobalSections (X : TopCat.{u}) : X.Sheaf AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
    (CategoryTheory.evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op ⊤)

instance abelianSheafGlobalSections_additive (X : TopCat.{u}) :
    (abelianSheafGlobalSections X).Additive where
  map_add := by intros; rfl

instance abelianSheafGlobalSections_preservesFiniteLimits (X : TopCat.{u}) :
    PreservesFiniteLimits (abelianSheafGlobalSections X) := by
  let ev := (CategoryTheory.evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op (⊤ : Opens X))
  exact @comp_preservesFiniteLimits _ _ _ _ _ _ (TopCat.Sheaf.forget AddCommGrpCat.{u} X) ev
    inferInstance (PreservesLimits.preservesFiniteLimits ev)

/-- Sheaf cohomology in degree `n` is the right derived functor of global sections.

Math Workspace anchor: h-7563e333283887b9 -/
def abelianSheafCohomology (X : TopCat.{u}) (n : ℕ) :
    X.Sheaf AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} := (abelianSheafGlobalSections X).rightDerived n

variable {X : TopCat.{u}}

/-- Any injective resolution computes the same cohomology of global sections.

Math Workspace anchor: h-7563e333283887b9 -/
def abelianSheafCohomologyIsoOfResolution {F : X.Sheaf AddCommGrpCat.{u}} (I : InjectiveResolution F)
    (n : ℕ) : (abelianSheafCohomology X n).obj F ≅
      (((abelianSheafGlobalSections X).mapHomologicalComplex (ComplexShape.up ℕ)) ⋙
        HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n).obj I.cocomplex :=
  I.isoRightDerivedObj (abelianSheafGlobalSections X) n

/-- A cochain map lifting a sheaf map gives the functorial morphism on cohomology under
the identifications for the two chosen injective resolutions.

Math Workspace anchor: h-d1df8c411a456d50 -/
theorem abelianSheafCohomologyIsoOfResolution_naturality {F G : X.Sheaf AddCommGrpCat.{u}}
    (f : F ⟶ G) (I : InjectiveResolution F) (J : InjectiveResolution G)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (n : ℕ) :
    (abelianSheafCohomology X n).map f ≫ (abelianSheafCohomologyIsoOfResolution J n).hom =
      (abelianSheafCohomologyIsoOfResolution I n).hom ≫
        ((abelianSheafGlobalSections X).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n).map φ :=
  InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ hφ (abelianSheafGlobalSections X) n

/-- Degree zero cohomology is naturally isomorphic to global sections.

Math Workspace anchor: h-d1df8c411a456d50 -/
def abelianSheafCohomologyZeroIso (X : TopCat.{u}) :
    abelianSheafCohomology X 0 ≅ abelianSheafGlobalSections X :=
  (abelianSheafGlobalSections X).rightDerivedZeroIsoSelf

/-- Restricting an injective abelian sheaf to an open subspace preserves injectivity.
The left adjoint is extension by zero, which sends monomorphisms to monomorphisms.

Math Workspace anchor: h-ad5e9cc9e02d73cb -/
theorem injective_openRestriction (U : Opens X) (I : X.Sheaf AddCommGrpCat.{u}) (hI : Injective I) :
    Injective ((TopCat.Sheaf.pullback AddCommGrpCat.{u} U.inclusion').obj I) := by
  letI : (openExtensionByZeroFunctor U).PreservesMonomorphisms :=
    (openExtensionByZeroFunctor U).preservesMonomorphisms_of_map_exact
      (fun S hS => openExtensionByZero_exact S hS)
  exact (openExtensionByZeroAdjunction U).map_injective I hI

/-- The restriction of an injective abelian sheaf has zero cohomology in each positive degree.

Math Workspace anchor: h-ad5e9cc9e02d73cb -/
theorem isZero_cohomology_restriction_injective_succ (U : Opens X) (I : X.Sheaf AddCommGrpCat.{u})
    (hI : Injective I) (n : ℕ) : IsZero ((abelianSheafCohomology (TopCat.of U) (n + 1)).obj
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} U.inclusion').obj I)) := by
  let J := (TopCat.Sheaf.pullback AddCommGrpCat.{u} U.inclusion').obj I
  have hJ : Injective J := injective_openRestriction U I hI
  exact @Functor.isZero_rightDerived_obj_injective_succ _ _ _ _ _ _ _
    (abelianSheafGlobalSections (TopCat.of U)) (abelianSheafGlobalSections_additive _) n J hJ

end

end MathLibrary.SheafTheory
