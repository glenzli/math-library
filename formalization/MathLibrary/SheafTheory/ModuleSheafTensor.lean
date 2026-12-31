import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.CommRingCat
import Mathlib.Topology.Sheaves.LocalPredicate

/-! # Tensor products of module sheaves and the coefficient sheaf as the tensor unit -/

namespace MathLibrary.SheafTheory

open CategoryTheory MonoidalCategory Opposite TopCat TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}}

/-- The coefficient sheaf viewed in rings, for Mathlib's category of module sheaves.

Math Workspace anchor: h-f6ec076b7b7c3c8e -/
abbrev moduleCoefficientRingSheaf (R : X.Sheaf CommRingCat.{u}) : X.Sheaf RingCat.{u} :=
  (sheafCompose (Opens.grothendieckTopology X)
    (forget₂ CommRingCat.{u} RingCat.{u})).obj R

variable (R : X.Sheaf CommRingCat.{u})

private abbrev coefficientPresheaf := R.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}

private theorem coefficientIdentityLocallyInjective :
    CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      (𝟙 (coefficientPresheaf R)) :=
  CategoryTheory.Presheaf.isLocallyInjective_of_injective _ _ (fun _ => Function.injective_id)

private theorem coefficientIdentityLocallySurjective :
    CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      (𝟙 (coefficientPresheaf R)) :=
  CategoryTheory.Presheaf.isLocallySurjective_of_surjective _ _ (fun _ => Function.surjective_id)

/-- Sheafification of module presheaves over a fixed coefficient sheaf.

Math Workspace anchor: h-f6ec076b7b7c3c8e -/
def moduleSheafify :
    PresheafOfModules.{u} (coefficientPresheaf R) ⥤
      SheafOfModules.{u} (moduleCoefficientRingSheaf R) :=
  @PresheafOfModules.sheafification.{u} (Opens X) _ (Opens.grothendieckTopology X)
    (coefficientPresheaf R) (moduleCoefficientRingSheaf R) (𝟙 (coefficientPresheaf R))
    (coefficientIdentityLocallyInjective R) (coefficientIdentityLocallySurjective R)
    inferInstance inferInstance

/-- Module sheafification is left adjoint to forgetting the sheaf condition.

Math Workspace anchor: h-f6ec076b7b7c3c8e -/
def moduleSheafifyAdjunction : moduleSheafify R ⊣ SheafOfModules.forget (moduleCoefficientRingSheaf R) :=
  @PresheafOfModules.sheafificationAdjunction.{u} (Opens X) _ (Opens.grothendieckTopology X)
    (coefficientPresheaf R) (moduleCoefficientRingSheaf R) (𝟙 (coefficientPresheaf R))
    (coefficientIdentityLocallyInjective R) (coefficientIdentityLocallySurjective R)
    inferInstance inferInstance

/-- The tensor product of module sheaves is the sheafification of their sectionwise tensor
product, using the same coefficient ring on each open set.

Math Workspace anchor: h-f6ec076b7b7c3c8e -/
def moduleSheafTensor (M N : SheafOfModules.{u} (moduleCoefficientRingSheaf R)) :
    SheafOfModules.{u} (moduleCoefficientRingSheaf R) :=
  (moduleSheafify R).obj (PresheafOfModules.Monoidal.tensorObj (R := R.presheaf) M.val N.val)

private def presheafLeftUnit (M : SheafOfModules.{u} (moduleCoefficientRingSheaf R)) :
    PresheafOfModules.Monoidal.tensorObj (R := R.presheaf)
      (SheafOfModules.unit (moduleCoefficientRingSheaf R)).val M.val ≅ M.val := by
  letI : MonoidalCategoryStruct (PresheafOfModules.{u} (coefficientPresheaf R)) :=
    PresheafOfModules.monoidalCategoryStruct (R := R.presheaf)
  let M' : PresheafOfModules.{u} (coefficientPresheaf R) := M.val
  exact λ_ M'

/-- Sectionwise multiplication describes the presheaf tensor unitor on pure tensors.

Math Workspace anchor: h-cd1dcf830f60e279 -/
theorem moduleSheafPresheafTensorLeftUnit_hom_tmul
    (M : SheafOfModules.{u} (moduleCoefficientRingSheaf R)) (V : Opens X)
    (a : R.presheaf.obj (op V)) (m : M.val.obj (op V)) :
    (presheafLeftUnit R M).hom.app (op V) (a ⊗ₜ[R.presheaf.obj (op V)] m) = a • m :=
  ModuleCat.MonoidalCategory.leftUnitor_hom_apply a m

/-- The inverse of the sectionwise tensor unitor sends a section to its tensor with one.

Math Workspace anchor: h-cd1dcf830f60e279 -/
theorem moduleSheafPresheafTensorLeftUnit_inv_apply
    (M : SheafOfModules.{u} (moduleCoefficientRingSheaf R)) (V : Opens X)
    (m : M.val.obj (op V)) :
    (presheafLeftUnit R M).inv.app (op V) m =
      (1 : R.presheaf.obj (op V)) ⊗ₜ[R.presheaf.obj (op V)] m :=
  ModuleCat.MonoidalCategory.leftUnitor_inv_apply (R := R.presheaf.obj (op V)) m

/-- The pointwise tensor of the coefficient sheaf and a module sheaf already satisfies the
sheaf condition.

Math Workspace anchor: h-cd1dcf830f60e279 -/
theorem moduleSheafPresheafTensorLeftUnit_isSheaf
    (M : SheafOfModules.{u} (moduleCoefficientRingSheaf R)) :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (PresheafOfModules.Monoidal.tensorObj (R := R.presheaf)
        (SheafOfModules.unit (moduleCoefficientRingSheaf R)).val M.val).presheaf :=
  (TopCat.Presheaf.isSheaf_iso_iff
    ((PresheafOfModules.toPresheaf _).mapIso (presheafLeftUnit R M))).mpr M.isSheaf

/-- Tensoring the coefficient sheaf with a module sheaf gives the original module sheaf.

Math Workspace anchor: h-cd1dcf830f60e279 -/
def moduleSheafTensorLeftUnitIso (M : SheafOfModules.{u} (moduleCoefficientRingSheaf R)) :
    moduleSheafTensor R (SheafOfModules.unit (moduleCoefficientRingSheaf R)) M ≅ M := by
  let J := Opens.grothendieckTopology X
  let adj := moduleSheafifyAdjunction R
  let F := SheafOfModules.toSheaf.{u} (moduleCoefficientRingSheaf R)
  let c := adj.counit.app M
  have hc : F.map c =
      (CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{u}).counit.app (F.obj M) :=
    @PresheafOfModules.toSheaf_map_sheafificationAdjunction_counit_app.{u} (Opens X) _
      J (coefficientPresheaf R) (moduleCoefficientRingSheaf R) (𝟙 (coefficientPresheaf R))
      (coefficientIdentityLocallyInjective R) (coefficientIdentityLocallySurjective R)
      inferInstance inferInstance M
  haveI : IsIso (F.map c) := hc.symm ▸
    (inferInstance : IsIso
      ((CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{u}).counit.app (F.obj M)))
  have hIso : IsIso c := isIso_of_reflects_iso c F
  exact (moduleSheafify R).mapIso (presheafLeftUnit R M) ≪≫
    @asIso _ _ _ _ c hIso

/-- The locally constant integer sheaf, realized as continuous functions to discrete integers.

Math Workspace anchor: h-cd1dcf830f60e279 -/
def locallyConstantIntegerRingSheaf (Y : TopCat.{0}) : Y.Sheaf CommRingCat.{0} := by
  let P := TopCat.presheafToTopCommRing Y (TopCommRingCat.of ℤ)
  let e : P ⋙ CategoryTheory.forget CommRingCat ≅ TopCat.presheafToTop Y (TopCat.of ℤ) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  exact ⟨P, (Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget CommRingCat) _).mpr
    ((Presheaf.isSheaf_iso_iff e).mpr (TopCat.sheafToTop (X := Y) (TopCat.of ℤ)).2)⟩

/-- The sections of the integer coefficient sheaf are locally constant functions.

Math Workspace anchor: h-cd1dcf830f60e279 -/
theorem integerRingSheaf_section_isLocallyConstant (Y : TopCat.{0}) (V : Opens Y)
    (s : (locallyConstantIntegerRingSheaf Y).presheaf.obj (op V)) :
    IsLocallyConstant (fun x : V =>
      (show (Opens.toTopCat Y).obj V ⟶ TopCat.of ℤ from s) x) :=
  (IsLocallyConstant.iff_continuous _).mpr
    (show (Opens.toTopCat Y).obj V ⟶ TopCat.of ℤ from s).hom.continuous

/-- The left unit isomorphism for the coefficient sheaf of locally constant integers.

Math Workspace anchor: h-cd1dcf830f60e279 -/
def locallyConstantIntegerTensorLeftUnitIso (Y : TopCat.{0})
    (M : SheafOfModules.{0} (moduleCoefficientRingSheaf (locallyConstantIntegerRingSheaf Y))) :
    moduleSheafTensor (locallyConstantIntegerRingSheaf Y)
      (SheafOfModules.unit (moduleCoefficientRingSheaf (locallyConstantIntegerRingSheaf Y))) M ≅ M :=
  moduleSheafTensorLeftUnitIso (locallyConstantIntegerRingSheaf Y) M

end

end MathLibrary.SheafTheory
