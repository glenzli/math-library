import MathLibrary.SheafTheory.ModuleStalks
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits

/-! # Kernels, cokernels, and exactness of module sheaves -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}} (A : X.Sheaf RingCat.{u})

private abbrev sheafifyModules :=
  PresheafOfModules.sheafification.{u} (R := A) (𝟙 A.obj)

private abbrev sheafifyModulesAdj :=
  PresheafOfModules.sheafificationAdjunction.{u} (R := A) (𝟙 A.obj)

private abbrev underlyingSheaf := SheafOfModules.toSheaf.{u} A

private def sheafifyModulesCounitIso :
    SheafOfModules.forget A ⋙ sheafifyModules A ≅ 𝟭 _ := by
  let F := underlyingSheaf A
  have h (M : SheafOfModules.{u} A) : IsIso ((sheafifyModulesAdj A).counit.app M) := by
    let c := (sheafifyModulesAdj A).counit.app M
    let J := Opens.grothendieckTopology X
    have hc : F.map c =
        (CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{u}).counit.app (F.obj M) :=
      PresheafOfModules.toSheaf_map_sheafificationAdjunction_counit_app (𝟙 A.obj) M
    haveI : IsIso (F.map c) := hc.symm ▸
      (inferInstance : IsIso
        ((CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{u}).counit.app (F.obj M)))
    exact isIso_of_reflects_iso c F
  exact NatIso.ofComponents (fun M => @asIso _ _ _ _ ((sheafifyModulesAdj A).counit.app M) (h M))
    (fun f => (sheafifyModulesAdj A).counit.naturality f)

private theorem moduleUnderlyingSheaf_preservesFiniteColimits :
    PreservesFiniteColimits (underlyingSheaf A) := by
  constructor
  intro K _ _
  constructor
  intro D
  let L := sheafifyModules A
  let F := underlyingSheaf A
  let Q := D ⋙ SheafOfModules.forget A
  let e : Q ⋙ L ≅ D :=
    Functor.associator D (SheafOfModules.forget A) L ≪≫
      Functor.isoWhiskerLeft D (sheafifyModulesCounitIso A) ≪≫
      Functor.rightUnitor D
  haveI : PreservesColimit Q L := inferInstance
  haveI : PreservesColimit Q (L ⋙ F) :=
    preservesColimit_of_natIso Q (PresheafOfModules.sheafificationCompToSheaf
      (𝟙 A.obj)).symm
  have h₁ := isColimitOfPreserves L (colimit.isColimit Q)
  have h₂ := isColimitOfPreserves (L ⋙ F) (colimit.isColimit Q)
  haveI : PreservesColimit (Q ⋙ L) F :=
    preservesColimit_of_preserves_colimit_cocone h₁ h₂
  exact preservesColimit_of_iso_diagram F e

/-- A module sheaf kernel is computed on every open set by the ordinary module kernel.

Math Workspace anchor: h-62b443405f536049 -/
def moduleSheafKernelSectionsIso {M N : SheafOfModules.{u} A} (f : M ⟶ N) (V : Opens X) :
    (SheafOfModules.evaluation A (op V)).obj (kernel f) ≅
      kernel ((SheafOfModules.evaluation A (op V)).map f) := by
  letI : (SheafOfModules.evaluation A (op V) :
      SheafOfModules.{u} A ⥤ ModuleCat.{u} (A.obj.obj (op V))).Additive :=
    ⟨by intro _ _ _ _; rfl⟩
  exact PreservesKernel.iso (SheafOfModules.evaluation A (op V)) f

/-- A module sheaf cokernel is the sheafification of the presheaf cokernel.

Math Workspace anchor: h-62b443405f536049 -/
def moduleSheafCokernelIso {M N : SheafOfModules.{u} A} (f : M ⟶ N) :
    (sheafifyModules A).obj (cokernel f.val) ≅ cokernel f := by
  let L := sheafifyModules A
  let e := sheafifyModulesCounitIso A
  let K := SheafOfModules.forget A
  exact PreservesCokernel.iso L f.val ≪≫
    cokernel.mapIso ((K ⋙ L).map f) f (e.app M) (e.app N) (e.hom.naturality f)

/-- Exactness of a module sheaf complex is equivalent to exactness after forgetting
the scalar actions.

Math Workspace anchor: h-62b443405f536049 -/
theorem moduleSheafUnderlying_exact_iff (S : ShortComplex (SheafOfModules.{u} A)) :
    (S.map (underlyingSheaf A)).Exact ↔ S.Exact := by
  letI := moduleUnderlyingSheaf_preservesFiniteColimits A
  exact S.exact_map_iff_of_faithful (underlyingSheaf A)

variable (R : X.Sheaf CommRingCat.{u})

/-- The module stalk functor preserves the addition of sheaf morphisms.

Math Workspace anchor: h-62b443405f536049 -/
instance moduleSheafStalk_additive (x : X) : (moduleSheafStalkFunctor R x).Additive := by
  constructor
  intro M N f g
  let B := forget₂ (ModuleCat (R.presheaf.stalk x)) AddCommGrpCat.{u}
  let P := SheafOfModules.forget.{u} (moduleCoefficientRingSheaf R) ⋙
    PresheafOfModules.toPresheaf (moduleCoefficientRingSheaf R).obj
  let T := Presheaf.stalkFunctor AddCommGrpCat.{u} x
  apply B.map_injective
  change T.map (P.map (f + g)) = T.map (P.map f) + T.map (P.map g)
  have h : P.map (f + g) = P.map f + P.map g := by
    exact @Functor.map_add _ _ _ _ _ _ P inferInstance _ _ f g
  rw [h]
  exact T.map_add

/-- Exactness of a complex of module sheaves can be checked using the actual modules over
the structure stalk rings.

Math Workspace anchor: h-62b443405f536049 -/
theorem moduleSheaf_exact_iff_stalks_exact
    (S : ShortComplex (SheafOfModules.{u} (moduleCoefficientRingSheaf R))) :
    S.Exact ↔ ∀ x : X, (S.map (moduleSheafStalkFunctor R x)).Exact := by
  let F := SheafOfModules.toSheaf.{u} (moduleCoefficientRingSheaf R)
  have hF : F.PreservesZeroMorphisms := ⟨by intro _ _; rfl⟩
  let T (x : X) := TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
    Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have hT (x : X) : (T x).PreservesZeroMorphisms := ⟨by
    intro G H
    change (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).map (0 : G ⟶ H)) = 0
    have h : (TopCat.Sheaf.forget AddCommGrpCat.{u} X).map (0 : G ⟶ H) = 0 := rfl
    rw [h]
    exact Functor.map_zero (Presheaf.stalkFunctor AddCommGrpCat.{u} x) _ _⟩
  have hFT (x : X) : (F ⋙ T x).PreservesZeroMorphisms := ⟨by
    intro M N
    change (T x).map (F.map (0 : M ⟶ N)) = 0
    rw [hF.map_zero M N]
    exact (hT x).map_zero _ _⟩
  let S₀ := @ShortComplex.map _ _ _ _ _ _ S F hF
  have hab : S₀.Exact ↔ ∀ x, (@ShortComplex.map _ _ _ _ _ _ S₀ (T x) (hT x)).Exact :=
    TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S₀
  have hx (x : X) :
      (S.map (moduleSheafStalkFunctor R x)).Exact ↔
        (@ShortComplex.map _ _ _ _ _ _ S₀ (T x) (hT x)).Exact := by
    let B := forget₂ (ModuleCat (R.presheaf.stalk x)) AddCommGrpCat.{u}
    rw [← (S.map (moduleSheafStalkFunctor R x)).exact_map_iff_of_faithful B]
    let e := @ShortComplex.mapNatIso _ _ _ _ _ _ S (moduleSheafStalkFunctor R x ⋙ B)
      (F ⋙ T x) inferInstance (hFT x) (moduleSheafStalkUnderlyingIso R x)
    exact ⟨ShortComplex.exact_of_iso e, ShortComplex.exact_of_iso e.symm⟩
  exact (moduleSheafUnderlying_exact_iff (moduleCoefficientRingSheaf R) S).symm.trans
    (hab.trans ⟨fun h x => (hx x).mpr (h x), fun h x => (hx x).mp (h x)⟩)

end

end MathLibrary.SheafTheory
