import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Sheafify

/-! # Natural comparison of stalks under inverse image -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

universe u v

variable {X Y : TopCat.{u}}

section Presheaves

variable (A : Type v) [Category.{u} A] [HasColimits A]

/-- The stalk of the presheaf inverse image at a point is naturally the original stalk
at its image.

Math Workspace anchor: h-464cf5d168ad2b4c -/
noncomputable def presheafPullbackStalkNatIso (f : X ⟶ Y) (x : X) :
    Presheaf.stalkFunctor A (f x) ≅ Presheaf.pullback A f ⋙ Presheaf.stalkFunctor A x :=
  NatIso.ofComponents (fun F => Presheaf.stalkPullbackIso A f F x) (fun {F G} φ => by
    change (Presheaf.stalkFunctor A (f x)).map φ ≫ Presheaf.stalkPullbackHom A f G x =
      Presheaf.stalkPullbackHom A f F x ≫ (Presheaf.stalkFunctor A x).map
        ((Presheaf.pullback A f).map φ)
    apply Presheaf.stalk_hom_ext F
    intro U hx
    let adj := Presheaf.pullbackPushforwardAdjunction A f
    have hunit : φ.app (op U) ≫ (adj.unit.app G).app (op U) =
        (adj.unit.app F).app (op U) ≫
          ((Presheaf.pullback A f).map φ).app (op ((Opens.map f).obj U)) :=
      congrArg (fun t => t.app (op U)) (adj.unit.naturality φ)
    let V := (Opens.map f).obj U
    let a := ((Presheaf.pullback A f).obj F).germ V x hx
    let b := ((Presheaf.pullback A f).obj G).germ V x hx
    let k := (Presheaf.stalkFunctor A x).map ((Presheaf.pullback A f).map φ)
    have hmap : a ≫ k = ((Presheaf.pullback A f).map φ).app (op V) ≫ b :=
      Presheaf.stalkFunctor_map_germ V x hx ((Presheaf.pullback A f).map φ)
    have h₁ := Presheaf.stalkFunctor_map_germ_assoc U (f x) hx φ (Presheaf.stalkPullbackHom A f G x)
    have h₂ := congrArg (fun k' => φ.app (op U) ≫ k')
      (Presheaf.germ_stalkPullbackHom A f G x U hx)
    have h₃ := (Category.assoc (φ.app (op U)) ((adj.unit.app G).app (op U)) b).symm.trans
      (congrArg (fun k' => k' ≫ b) hunit)
    have h₄ := (Category.assoc ((adj.unit.app F).app (op U))
      (((Presheaf.pullback A f).map φ).app (op V)) b).trans
      (congrArg (fun k' => (adj.unit.app F).app (op U) ≫ k') hmap.symm)
    have h₅ := (Category.assoc ((adj.unit.app F).app (op U)) a k).symm.trans
      (congrArg (fun k' => k' ≫ k) (Presheaf.germ_stalkPullbackHom A f F x U hx)).symm
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans (Category.assoc _ _ _))))))

/-- Sheafification commutes naturally with taking a stalk.

Math Workspace anchor: h-464cf5d168ad2b4c -/
noncomputable def sheafificationStalkNatIso [HasTerminal A]
    [HasWeakSheafify (Opens.grothendieckTopology X) A] (x : X) :
    Presheaf.stalkFunctor A x ≅
      sheafification (Opens.grothendieckTopology X) A ⋙ Presheaf.stalkFunctor A x :=
  NatIso.ofComponents (fun F => by
    let m := (Presheaf.stalkFunctor A x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) F)
    have hm : IsIso m :=
      Presheaf.stalkFunctor_map_unit_toSheafify_isIso x A F
    exact (@asIso A _ _ _ m hm : F.stalk x ≅
      Presheaf.stalk (sheafify (Opens.grothendieckTopology X) F) x))
    (fun {F G} φ => by
    let J := Opens.grothendieckTopology X
    let T := Presheaf.stalkFunctor A x
    change T.map φ ≫ T.map (CategoryTheory.toSheafify J G) =
      T.map (CategoryTheory.toSheafify J F) ≫ T.map (CategoryTheory.sheafifyMap J φ)
    rw [← T.map_comp, ← T.map_comp]
    exact congrArg T.map (CategoryTheory.toSheafify_naturality J φ))

end Presheaves

section Sheaves

variable (A : Type v) [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
variable [∀ M N, FunLike (FA M N) (CA M) (CA N)] [ConcreteCategory.{u} A FA]
variable [HasColimits A] [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- The stalk of a sheaf inverse image is naturally the original stalk at the image point.

Math Workspace anchor: h-464cf5d168ad2b4c -/
noncomputable def sheafPullbackStalkNatIso (f : X ⟶ Y) (x : X) :
    TopCat.Sheaf.pullback A f ⋙ TopCat.Sheaf.forget A X ⋙ Presheaf.stalkFunctor A x ≅
      TopCat.Sheaf.forget A Y ⋙ Presheaf.stalkFunctor A (f x) := by
  let R := TopCat.Sheaf.forget A Y
  let P := Presheaf.pullback A f
  let Q := presheafToSheaf (Opens.grothendieckTopology X) A
  let U := TopCat.Sheaf.forget A X
  let T := Presheaf.stalkFunctor A x
  exact Functor.isoWhiskerRight (TopCat.Sheaf.pullbackIso A f) (U ⋙ T) ≪≫
    Functor.associator R (P ⋙ Q) (U ⋙ T) ≪≫
    Functor.isoWhiskerLeft R (Functor.associator P Q (U ⋙ T) ≪≫
      Functor.isoWhiskerLeft P ((Functor.associator Q U T).symm ≪≫
        (sheafificationStalkNatIso A x).symm) ≪≫
      (presheafPullbackStalkNatIso A f x).symm)

end Sheaves

/-- Direct image of abelian-group sheaves is additive, by its componentwise action.

Math Workspace anchor: h-464cf5d168ad2b4c -/
theorem abelianSheafPushforward_additive (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive where
  map_add := by intro _ _ _ _; rfl

/-- The adjunction for inverse and direct image of abelian-group sheaves is additive
on the two Hom groups.

Math Workspace anchor: h-464cf5d168ad2b4c -/
noncomputable def abelianSheafPullbackHomAddEquiv (f : X ⟶ Y) (G : Y.Sheaf AddCommGrpCat.{u})
    (F : X.Sheaf AddCommGrpCat.{u}) :
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj G ⟶ F) ≃+
      (G ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  letI : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive := abelianSheafPushforward_additive f
  letI : (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).Additive := adj.left_adjoint_additive
  exact adj.homAddEquiv G F

/-- Inverse image for abelian-group sheaves sends exact short complexes to exact short complexes.

Math Workspace anchor: h-464cf5d168ad2b4c -/
theorem abelianSheafPullback_exact (f : X ⟶ Y) (S : ShortComplex (Y.Sheaf AddCommGrpCat.{u}))
    (hS : S.Exact) :
    letI : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive := abelianSheafPushforward_additive f
    letI : (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).Additive :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).left_adjoint_additive
    (S.map (TopCat.Sheaf.pullback AddCommGrpCat.{u} f)).Exact := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  letI : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive := abelianSheafPushforward_additive f
  letI : (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).Additive := adj.left_adjoint_additive
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro x
  exact ShortComplex.exact_of_iso (S.mapNatIso (sheafPullbackStalkNatIso AddCommGrpCat.{u} f x).symm)
    ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS (f x))

end MathLibrary.SheafTheory
