import MathLibrary.SheafTheory.ModuleSheafExactness
import MathLibrary.SheafTheory.ModuleTensorStalks
import MathLibrary.SheafTheory.PullbackStalks
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-! # Stalks and right exactness of the tensor product of module sheaves -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopCat TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}} (R : X.Sheaf CommRingCat.{u})

private abbrev RCat := moduleCoefficientRingSheaf R
private abbrev StalkModules (x : X) := ModuleCat.{u} (R.presheaf.stalk x)

private def presheafTensorLeft (M : SheafOfModules.{u} (RCat R)) :
    PresheafOfModules.{u} (RCat R).obj ⥤ PresheafOfModules.{u} (RCat R).obj := by
  letI : MonoidalCategory (PresheafOfModules.{u} (RCat R).obj) :=
    PresheafOfModules.monoidalCategory (R := R.presheaf)
  exact MonoidalCategory.tensorLeft M.val

/-- Tensoring on the left by a fixed module sheaf is a functor.

Math Workspace anchor: h-d5e2e537977c15e9 -/
def moduleSheafTensorLeftFunctor (M : SheafOfModules.{u} (RCat R)) :
    SheafOfModules.{u} (RCat R) ⥤ SheafOfModules.{u} (RCat R) :=
  SheafOfModules.forget (RCat R) ⋙ presheafTensorLeft R M ⋙ moduleSheafify R

private def moduleStalkSheafificationIso (x : X) :
    modulePresheafStalkFunctor R.presheaf x ≅ moduleSheafify R ⋙ moduleSheafStalkFunctor R x := by
  let S := modulePresheafStalkFunctor R.presheaf x
  let a := moduleSheafifyAdjunction R
  let B := forget₂ (StalkModules R x) AddCommGrpCat.{u}
  let P := Presheaf.stalkFunctor AddCommGrpCat.{u} x
  let e (M : PresheafOfModules.{u} (RCat R).obj) := S.map (a.unit.app M)
  have he (M : PresheafOfModules.{u} (RCat R).obj) : IsIso (e M) := by
    have h : B.map (e M) = P.map (CategoryTheory.toSheafify (Opens.grothendieckTopology X) M.presheaf) := rfl
    haveI : IsIso (B.map (e M)) := h.symm ▸
      Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} M.presheaf
    exact isIso_of_reflects_iso (e M) B
  exact NatIso.ofComponents (fun M => @asIso _ _ _ _ (e M) (he M)) (fun {M N} f => by
    change S.map f ≫ S.map (a.unit.app N) = S.map (a.unit.app M) ≫
      S.map ((moduleSheafify R ⋙ SheafOfModules.forget (RCat R)).map f)
    rw [← S.map_comp, ← S.map_comp]
    exact congrArg S.map (a.unit.naturality f))

/-- The stalk of the sheaf tensor product is canonically the tensor product of the stalk
modules over the coefficient stalk ring.

Math Workspace anchor: h-d5e2e537977c15e9 -/
def moduleSheafTensorStalkIso (M N : SheafOfModules.{u} (RCat R)) (x : X) :
    (moduleSheafStalkFunctor R x).obj (moduleSheafTensor R M N) ≅
      (moduleSheafStalkFunctor R x).obj M ⊗ (moduleSheafStalkFunctor R x).obj N :=
  (moduleStalkSheafificationIso R x).symm.app
      (PresheafOfModules.Monoidal.tensorObj (R := R.presheaf) M.val N.val) ≪≫
    (presheafTensorStalkLinearEquiv R.presheaf M.val N.val x).toModuleIso

/-- A pair of module sheaf morphisms induces a morphism between their tensor products.

Math Workspace anchor: h-d5e2e537977c15e9 -/
def moduleSheafTensorMap {M N P Q : SheafOfModules.{u} (RCat R)} (f : M ⟶ P) (g : N ⟶ Q) :
    moduleSheafTensor R M N ⟶ moduleSheafTensor R P Q :=
  (moduleSheafify R).map (PresheafOfModules.Monoidal.tensorHom (R := R.presheaf) f.val g.val)

/-- The stalk comparison is natural in both module-sheaf arguments.

Math Workspace anchor: h-d5e2e537977c15e9 -/
theorem moduleSheafTensorStalkIso_naturality {M N P Q : SheafOfModules.{u} (RCat R)}
    (x : X) (f : M ⟶ P) (g : N ⟶ Q) :
    (moduleSheafStalkFunctor R x).map (moduleSheafTensorMap R f g) ≫
      (moduleSheafTensorStalkIso R P Q x).hom =
      (moduleSheafTensorStalkIso R M N x).hom ≫
        ((moduleSheafStalkFunctor R x).map f ⊗ₘ (moduleSheafStalkFunctor R x).map g) := by
  let S := modulePresheafStalkFunctor R.presheaf x
  let F := moduleSheafStalkFunctor R x
  let L := moduleSheafify R
  let e := moduleStalkSheafificationIso R x
  let m := PresheafOfModules.Monoidal.tensorHom (R := R.presheaf) f.val g.val
  let c₁ := (presheafTensorStalkLinearEquiv R.presheaf M.val N.val x).toModuleIso.hom
  let c₂ := (presheafTensorStalkLinearEquiv R.presheaf P.val Q.val x).toModuleIso.hom
  change F.map (L.map m) ≫ e.inv.app _ ≫ c₂ = (e.inv.app _ ≫ c₁) ≫ (F.map f ⊗ₘ F.map g)
  have h := e.inv.naturality_assoc m c₂
  erw [h, Category.assoc]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  exact presheafTensorStalk_naturality R.presheaf M.val N.val x f.val g.val t

/-- The stalk comparison is a natural isomorphism for tensoring by a fixed module sheaf.

Math Workspace anchor: h-d5e2e537977c15e9 -/
def moduleSheafTensorLeftStalkNatIso (M : SheafOfModules.{u} (RCat R)) (x : X) :
    moduleSheafTensorLeftFunctor R M ⋙ moduleSheafStalkFunctor R x ≅
      moduleSheafStalkFunctor R x ⋙
        MonoidalCategory.tensorLeft ((moduleSheafStalkFunctor R x).obj M) :=
  NatIso.ofComponents (fun N => moduleSheafTensorStalkIso R M N x) (fun f => by
    have h := moduleSheafTensorStalkIso_naturality R x (𝟙 M) f
    rw [(moduleSheafStalkFunctor R x).map_id M] at h
    exact h)

private theorem presheafTensorLeft_additive (M : SheafOfModules.{u} (RCat R)) :
    (presheafTensorLeft R M).Additive := by
  constructor
  intro N P f g
  apply PresheafOfModules.hom_ext
  intro V
  letI : MonoidalCategoryStruct (ModuleCat.{u} ((RCat R).obj.obj V)) :=
    @ModuleCat.MonoidalCategory.instMonoidalCategoryStruct (R.presheaf.obj V) inferInstance
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  let i := 𝟙 (M.val.obj V)
  let f' := f.app V
  let g' := g.app V
  change (i ⊗ₘ (f' + g')) (m ⊗ₜ[R.presheaf.obj V] n) =
    (i ⊗ₘ f') (m ⊗ₜ[R.presheaf.obj V] n) + (i ⊗ₘ g') (m ⊗ₜ[R.presheaf.obj V] n)
  have h := ModuleCat.MonoidalCategory.tensorHom_tmul (R := R.presheaf.obj V) i (f' + g') m n
  have hf := ModuleCat.MonoidalCategory.tensorHom_tmul (R := R.presheaf.obj V) i f' m n
  have hg := ModuleCat.MonoidalCategory.tensorHom_tmul (R := R.presheaf.obj V) i g' m n
  have hadd := TensorProduct.tmul_add (R := R.presheaf.obj V) (i.hom m) (f'.hom n) (g'.hom n)
  exact h.trans (hadd.trans (congrArg₂ (· + ·) hf.symm hg.symm))

local instance tensorLeft_additive (M : SheafOfModules.{u} (RCat R)) :
    (moduleSheafTensorLeftFunctor R M).Additive := by
  letI := presheafTensorLeft_additive R M
  have hforget : (SheafOfModules.forget.{u} (moduleCoefficientRingSheaf R)).Additive :=
    ⟨by intro _ _ _ _; rfl⟩
  letI : (moduleSheafify R).Additive :=
    @Adjunction.left_adjoint_additive _ _ _ _ _ _ _ _ (moduleSheafifyAdjunction R) hforget
  constructor
  intro N P f g
  let D := SheafOfModules.forget (RCat R)
  let T := presheafTensorLeft R M
  let L := moduleSheafify R
  change L.map (T.map (D.map (f + g))) = L.map (T.map (D.map f)) + L.map (T.map (D.map g))
  have h : D.map (f + g) = D.map f + D.map g := rfl
  rw [h, Functor.map_add T]
  exact Functor.map_add L

private theorem stalks_preserve_shortExact (x : X)
    (S : ShortComplex (SheafOfModules.{u} (RCat R))) (hS : S.ShortExact) :
    (S.map (moduleSheafStalkFunctor R x)).ShortExact := by
  let T := moduleSheafStalkFunctor R x
  letI : T.Additive := moduleSheafStalk_additive R x
  have he (S : ShortComplex (SheafOfModules.{u} (RCat R))) (h : S.Exact) :
      (S.map T).Exact := (moduleSheaf_exact_iff_stalks_exact R S).mp h x
  have hh := ((Functor.exact_tfae T).out 1 0).mp he
  exact hh S hS

private theorem epi_of_module_stalk_epi {M N : SheafOfModules.{u} (RCat R)} (f : M ⟶ N)
    (h : ∀ x, Epi ((moduleSheafStalkFunctor R x).map f)) : Epi f := by
  let S := ShortComplex.mk f (0 : N ⟶ N) comp_zero
  apply (S.exact_iff_epi rfl).mp
  apply (moduleSheaf_exact_iff_stalks_exact R S).mpr
  intro x
  let F := moduleSheafStalkFunctor R x
  letI : F.Additive := moduleSheafStalk_additive R x
  have hz : (S.map F).g = 0 := Functor.map_zero F N N
  exact ((S.map F).exact_iff_epi hz).mpr (h x)

/-- Tensoring by a fixed module sheaf is right exact.

Math Workspace anchor: h-d5e2e537977c15e9 -/
theorem moduleSheafTensorLeft_rightExact (M : SheafOfModules.{u} (RCat R)) :
    PreservesFiniteColimits (moduleSheafTensorLeftFunctor R M) := by
  let F := moduleSheafTensorLeftFunctor R M
  letI : F.Additive := tensorLeft_additive R M
  apply (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mpr
  intro S hS
  have hs (x : X) : ((S.map F).map (moduleSheafStalkFunctor R x)).Exact ∧
      Epi ((moduleSheafStalkFunctor R x).map (F.map S.g)) := by
    let T := moduleSheafStalkFunctor R x
    letI : T.Additive := moduleSheafStalk_additive R x
    let G := MonoidalCategory.tensorLeft (T.obj M)
    haveI : PreservesFiniteColimits G := inferInstance
    let e := S.mapNatIso (moduleSheafTensorLeftStalkNatIso R M x)
    obtain ⟨hex, hepi⟩ := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi G).mp
      inferInstance (S.map T) (stalks_preserve_shortExact R x S hS)
    have he : Epi (((S.map T).map G).g) := hepi
    refine ⟨ShortComplex.exact_of_iso e.symm hex, ?_⟩
    have h : e.inv.τ₂ ≫ ((S.map F).map T).g = ((S.map T).map G).g ≫ e.inv.τ₃ :=
      e.inv.comm₂₃
    haveI : Epi (e.inv.τ₂ ≫ ((S.map F).map T).g) := by
      haveI : IsIso e.inv.τ₃ := (ShortComplex.π₃.mapIso e.symm).isIso_hom
      exact h.symm ▸ epi_comp' he (IsIso.epi_of_iso e.inv.τ₃)
    exact epi_of_epi e.inv.τ₂ ((S.map F).map T).g
  exact ⟨(moduleSheaf_exact_iff_stalks_exact R (S.map F)).mpr (fun x => (hs x).1),
    epi_of_module_stalk_epi R (F.map S.g) (fun x => (hs x).2)⟩

end

end MathLibrary.SheafTheory
