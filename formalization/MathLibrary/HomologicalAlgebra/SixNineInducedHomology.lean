import MathLibrary.HomologicalAlgebra.CyclicSixNineLifts
import Mathlib.Algebra.Homology.SingleHomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex ZeroObject

namespace MathLibrary.HomologicalAlgebra.SixNineInducedHomology
open CyclicSixNineLifts

abbrev B2 := ModuleCat.of ℤ (ZMod 2)
abbrev B3 := ModuleCat.of ℤ (ZMod 3)

/-- The two coefficients of the already verified actual base chain map. -/
theorem baseMapComponents :
    (liftFamily 0).f 0 = mul 3 ∧ (liftFamily 0).f 1 = mul 2 :=
  ⟨baseLift_f0,baseLift_f1⟩

/-- The actual H0 coordinate is obtained from the resolution's true
augmentation quasi-isomorphism and the single-complex homology iso. -/
noncomputable def H0 (m : ℕ) (hm : m ≠ 0) :
    (P m hm).complex.homology 0 ≅ ModuleCat.of ℤ (ZMod m) := by
  letI : QuasiIsoAt (P m hm).π 0 := QuasiIso.quasiIsoAt 0
  letI : IsIso (homologyMap (P m hm).π 0) :=
    (quasiIsoAt_iff_isIso_homologyMap (P m hm).π 0).1 inferInstance
  exact asIso (homologyMap (P m hm).π 0) ≪≫ singleObjHomologySelfIso _ _ _

/-- The actual map induced on H0 is exactly the residue map [x]↦[3x]. -/
theorem induced_coordinate :
    homologyMap (liftFamily 0) 0 ≫ (H0 9 (by decide)).hom =
      (H0 6 (by decide)).hom ≫ augMap := by
  change homologyMap (liftFamily 0) 0 ≫
    (homologyMap P9.π 0 ≫ (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 B9).hom) =
    (homologyMap P6.π 0 ≫ (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 B6).hom) ≫ augMap
  rw [← Category.assoc, ← homologyMap_comp, liftFamily_commutes,homologyMap_comp,
    Category.assoc, singleObjHomologySelfIso_hom_naturality,Category.assoc]

/-- Computable finite representative maps used to compute the literal subgroups. -/
def triple26Add : ZMod 2 →+ ZMod 6 where
  toFun x := 3 * (x.val : ZMod 6)
  map_zero' := by decide
  map_add' x y := by decide +revert

def triple39Add : ZMod 3 →+ ZMod 9 where
  toFun x := 3 * (x.val : ZMod 9)
  map_zero' := by decide
  map_add' x y := by decide +revert

def triple69Add : ZMod 6 →+ ZMod 9 where
  toFun x := 3 * (x.val : ZMod 9)
  map_zero' := by decide
  map_add' x y := by decide +revert

def triple26 : B2 ⟶ B6 := ModuleCat.ofHom triple26Add.toIntLinearMap
def triple39 : B3 ⟶ B9 := ModuleCat.ofHom triple39Add.toIntLinearMap
def triple69 : B6 ⟶ B9 := ModuleCat.ofHom triple69Add.toIntLinearMap
def red63 : B6 ⟶ B3 :=
  ModuleCat.ofHom (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)).toAddMonoidHom.toIntLinearMap
def red93 : B9 ⟶ B3 :=
  ModuleCat.ofHom (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)).toAddMonoidHom.toIntLinearMap

/-- The finite computation really is the map induced by the augmentation,
not merely a different map with the same kernel. -/
theorem augMap_eq : augMap = triple69 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ZMod 6 at x
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  let s : B6 ⟶ B9 := triple69
  have h1 : augMap (1 : ZMod 6) = s (1 : ZMod 6) := by
    rw [show (1 : ZMod 6) = ((1 : ℤ) : ZMod 6) by simp,augMap_apply]
    rfl
  change augMap.hom (z : ZMod 6) = s.hom (z : ZMod 6)
  rw [show (z : ZMod 6) = z • (1 : ZMod 6) by simp,
    map_smul,map_smul]
  exact congrArg (fun w : ZMod 9 => z • w) h1

theorem kernel_classes (x : ZMod 6) : augMap x = 0 ↔ x = 0 ∨ x = 3 := by
  rw [augMap_eq]
  change triple69Add x = 0 ↔ x = 0 ∨ x = 3
  decide +revert

theorem image_classes (y : ZMod 9) :
    (∃ x : ZMod 6, augMap x = y) ↔ y = 0 ∨ y = 3 ∨ y = 6 := by
  rw [augMap_eq]
  change (∃ x : ZMod 6, triple69Add x = y) ↔ y = 0 ∨ y = 3 ∨ y = 6
  decide +revert

theorem kernelFunctionExact : Function.Exact triple26.hom augMap.hom := by
  rw [augMap_eq]
  change ∀ y : ZMod 6, triple69Add y = 0 ↔ ∃ x : ZMod 2, triple26Add x = y
  decide

theorem cokernelFunctionExact : Function.Exact augMap.hom red93.hom := by
  rw [augMap_eq]
  change ∀ y : ZMod 9, (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) y = 0 ↔
    ∃ x : ZMod 6, triple69Add x = y
  decide

theorem kernelMono : Mono triple26 := by
  rw [ModuleCat.mono_iff_injective]
  change Function.Injective triple26Add
  decide

theorem cokernelEpi : Epi red93 := by
  rw [ModuleCat.epi_iff_surjective]
  exact ZMod.castHom_surjective (by decide : 3 ∣ 9)

noncomputable def kernelRow : ShortComplex C :=
  ShortComplex.mk triple26 augMap (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (kernelFunctionExact _).2 ⟨x,rfl⟩)

theorem kernelRowExact : kernelRow.Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact kernelFunctionExact

noncomputable def cokernelRow : ShortComplex C :=
  ShortComplex.mk augMap red93 (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (cokernelFunctionExact _).2 ⟨x,rfl⟩)

theorem cokernelRowExact : cokernelRow.Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact cokernelFunctionExact

/-- The actual kernel and cokernel in ModuleCat. -/
noncomputable def kernelIso : kernel augMap ≅ B2 := by
  letI : Mono kernelRow.f := kernelMono
  exact (kernelIsKernel augMap).conePointUniqueUpToIso kernelRowExact.fIsKernel

noncomputable def cokernelIso : cokernel augMap ≅ B3 := by
  letI : Epi cokernelRow.g := cokernelEpi
  exact (cokernelIsCokernel augMap).coconePointUniqueUpToIso cokernelRowExact.gIsCokernel

theorem kernelIso_comm : kernelIso.hom ≫ triple26 = kernel.ι augMap := by
  letI : Mono kernelRow.f := kernelMono
  exact IsLimit.conePointUniqueUpToIso_hom_comp
    (kernelIsKernel augMap) kernelRowExact.fIsKernel WalkingParallelPair.zero

theorem cokernelIso_comm : cokernel.π augMap ≫ cokernelIso.hom = red93 := by
  letI : Epi cokernelRow.g := cokernelEpi
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel augMap) cokernelRowExact.gIsCokernel WalkingParallelPair.one

theorem imageFactor : red63 ≫ triple39 = augMap := by
  rw [augMap_eq]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change triple39Add ((ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)) x) = triple69Add x
  decide +revert

theorem imageMono : Mono triple39 := by
  rw [ModuleCat.mono_iff_injective]
  change Function.Injective triple39Add
  decide

theorem imageEpi : Epi red63 := by
  rw [ModuleCat.epi_iff_surjective]
  exact ZMod.castHom_surjective (by decide : 3 ∣ 6)

noncomputable def imageFactorization : StrongEpiMonoFactorisation augMap := by
  letI : Mono triple39 := imageMono
  letI : Epi red63 := imageEpi
  exact { I := B3, e := red63, m := triple39, fac := imageFactor, e_strong_epi := strongEpi_of_epi red63 }

noncomputable def imageIso : image augMap ≅ B3 :=
  IsImage.isoExt (Image.isImage augMap) imageFactorization.toMonoIsImage

theorem imageIso_comm : imageIso.hom ≫ triple39 = image.ι augMap :=
  IsImage.isoExt_hom_m (Image.isImage augMap) imageFactorization.toMonoIsImage

/-- Actual kernel and cokernel of the actual induced homology morphism,
transported by the proven coordinate square. -/
noncomputable def inducedKernelIso : kernel (homologyMap (liftFamily 0) 0) ≅ B2 :=
  kernel.mapIso _ _ (H0 6 (by decide)) (H0 9 (by decide)) induced_coordinate ≪≫ kernelIso

noncomputable def inducedCokernelIso : cokernel (homologyMap (liftFamily 0) 0) ≅ B3 :=
  cokernel.mapIso _ _ (H0 6 (by decide)) (H0 9 (by decide)) induced_coordinate ≪≫ cokernelIso

noncomputable def inducedImageFactorization :
    StrongEpiMonoFactorisation (homologyMap (liftFamily 0) 0) := by
  letI : Mono triple39 := imageMono
  letI : Epi red63 := imageEpi
  let p := H0 6 (by decide)
  let q := H0 9 (by decide)
  refine { I := B3
           e := p.hom ≫ red63
           m := triple39 ≫ q.inv
           fac := ?_
           e_strong_epi := strongEpi_of_epi _ }
  apply (cancel_mono q.hom).1
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [imageFactor]
  exact induced_coordinate.symm

/-- Actual image of the actual induced homology map, not just the
cardinality of a chosen set of residue classes. -/
noncomputable def inducedImageIso : image (homologyMap (liftFamily 0) 0) ≅ B3 :=
  IsImage.isoExt (Image.isImage _) inducedImageFactorization.toMonoIsImage

end MathLibrary.HomologicalAlgebra.SixNineInducedHomology
