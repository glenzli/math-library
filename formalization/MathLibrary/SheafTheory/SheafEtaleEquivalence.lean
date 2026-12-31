import MathLibrary.SheafTheory.ContinuousSections
import Mathlib.CategoryTheory.Comma.Over.Basic

/-! # The equivalence between sheaves of types and local homeomorphisms over the base -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace
open TopCat.subpresheafToTypes

universe u

variable {X : TopCat.{u}}

namespace GermSpace

variable {F G H : X.Presheaf (Type u)}

/-- A presheaf morphism acts on each fiber of the germ space by its stalk map.

Math Workspace anchor: h-e67e7df3ea28e874 -/
noncomputable def map (φ : F ⟶ G) (z : GermSpace F) : GermSpace G :=
  ⟨z.point, (TopCat.Presheaf.stalkFunctor (Type u) z.point).map φ z.germ⟩

/-- Maps of germ spaces take a section chart to the chart of its image section.

Math Workspace anchor: h-e67e7df3ea28e874 -/
theorem map_chartMap (φ : F ⟶ G) (U : Opens X) (s : F.obj (op U)) (x : U) :
    map φ (chartMap U s x) = chartMap U (φ.app (op U) s) x :=
  congrArg (GermSpace.mk x.1) (TopCat.Presheaf.stalkFunctor_map_germ_apply U x.1 x.2 φ s)

/-- The maps induced by presheaf morphisms are continuous on the germ spaces.

Math Workspace anchor: h-e67e7df3ea28e874 -/
theorem continuous_map (φ : F ⟶ G) : Continuous (map φ) := by
  apply continuous_of_chartMap
  intro U s
  convert continuous_chartMap U (φ.app (op U) s) using 1
  exact funext (map_chartMap φ U s)

/-- Identity morphisms induce identity maps on germ spaces.

Math Workspace anchor: h-e67e7df3ea28e874 -/
theorem map_id_apply (z : GermSpace F) : map (𝟙 F) z = z := by
  rcases z with ⟨x, a⟩
  exact congrArg (GermSpace.mk x) (FunctorToTypes.map_id_apply _ a)

/-- The maps of germ spaces respect composition of presheaf morphisms.

Math Workspace anchor: h-e67e7df3ea28e874 -/
theorem map_comp_apply (φ : F ⟶ G) (ψ : G ⟶ H) (z : GermSpace F) :
    map (φ ≫ ψ) z = map ψ (map φ z) :=
  congrArg (GermSpace.mk z.point) (FunctorToTypes.map_comp_apply _ φ ψ z.germ)

/-- A stalk is the corresponding fiber of the germ-space projection.

Math Workspace anchor: h-e67e7df3ea28e874 -/
def stalkEquivFiber (F : X.Presheaf (Type u)) (x : X) :
    F.stalk x ≃ {z : GermSpace F // z.point = x} where
  toFun a := ⟨⟨x, a⟩, rfl⟩
  invFun z := z.2 ▸ z.1.germ
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨_, _⟩, h⟩; cases h; rfl

/-- Send a section to its continuous section of the germ-space projection.

Math Workspace anchor: h-e67e7df3ea28e874 -/
noncomputable def toSections (F : X.Presheaf (Type u)) :
    F ⟶ (sectionsSheaf (GermSpace.point : GermSpace F → X)).presheaf where
  app U s := ⟨fun x => ⟨chartMap U.unop s x, rfl⟩, continuous_chartMap U.unop s⟩
  naturality U V i := by
    funext s
    apply ContinuousSection.ext
    intro x
    exact congrArg (GermSpace.mk x.1) (F.germ_res_apply i.unop x.1 x.2 s)

/-- Turning a section into its section of the germ projection is natural in the presheaf.

Math Workspace anchor: h-e67e7df3ea28e874 -/
theorem toSections_naturality (φ : F ⟶ G) :
    toSections F ≫ sectionsMap (map φ) (continuous_map φ) (fun _ => rfl) =
      φ ≫ toSections G := by
  apply NatTrans.ext
  funext U s
  apply ContinuousSection.ext
  intro x
  exact map_chartMap φ U.unop s x

/-- On each stalk, the section-to-germ map followed by evaluation is the stalk's
identification with the fiber.

Math Workspace anchor: h-b9a18defda734162 -/
theorem stalkToFiber_toSections (F : X.Presheaf (Type u)) (x : X) (a : F.stalk x) :
    stalkToFiber (continuousSectionPredicate (GermSpace.point : GermSpace F → X)) x
        ((TopCat.Presheaf.stalkFunctor (Type u) x).map (toSections F) a) =
      stalkEquivFiber F x a := by
  obtain ⟨U, hx, s, rfl⟩ := F.germ_exist x a
  have h := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx (toSections F) s
  change (TopCat.Presheaf.stalkFunctor (Type u) x).map (toSections F) (F.germ U x hx s) =
    (sectionsSheaf (GermSpace.point : GermSpace F → X)).presheaf.germ U x hx
      ((toSections F).app (op U) s) at h
  exact (congrArg
    (stalkToFiber (continuousSectionPredicate (GermSpace.point : GermSpace F → X)) x) h).trans
      (stalkToFiber_germ (continuousSectionPredicate (GermSpace.point : GermSpace F → X))
        U x hx ((toSections F).app (op U) s))

/-- Corollary 2.10. The section-to-germ morphism is bijective on stalks for every presheaf.

Math Workspace anchor: h-b9a18defda734162 -/
theorem toSections_stalk_bijective (F : X.Presheaf (Type u)) (x : X) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor (Type u) x).map (toSections F)) := by
  let p : GermSpace F → X := GermSpace.point
  let q := stalkToFiber (continuousSectionPredicate p) x
  have hq : Function.Bijective q := sectionStalkToFiber_bijective (isLocalHomeomorph_point F) x
  refine ⟨?_, ?_⟩
  · intro a b hab
    apply (stalkEquivFiber F x).injective
    exact (stalkToFiber_toSections F x a).symm.trans
      ((congrArg q hab).trans (stalkToFiber_toSections F x b))
  · intro b
    let a := (stalkEquivFiber F x).symm (q b)
    exact ⟨a, hq.1 ((stalkToFiber_toSections F x a).trans
      ((stalkEquivFiber F x).apply_symm_apply (q b)))⟩

/-- The two constructions compose to the identity on each germ space.

Math Workspace anchor: h-e67e7df3ea28e874 -/
theorem evaluate_map_toSections (F : X.Presheaf (Type u)) (z : GermSpace F) :
    evaluateSectionGerm (GermSpace.point : GermSpace F → X) (map (toSections F) z) = z :=
  congrArg Subtype.val (stalkToFiber_toSections F z.point z.germ)

end GermSpace

/-- Germ evaluation commutes with continuous maps over the base.

Math Workspace anchor: h-e67e7df3ea28e874 -/
theorem evaluateSectionGerm_naturality {E D : Type u} [TopologicalSpace E] [TopologicalSpace D]
    {p : E → X} {q : D → X} (f : E → D) (hf : Continuous f) (hbase : ∀ e, q (f e) = p e)
    (z : GermSpace (sectionsSheaf p).presheaf) :
    evaluateSectionGerm q (GermSpace.map (sectionsMap f hf hbase) z) =
      f (evaluateSectionGerm p z) := by
  rcases z with ⟨x, a⟩
  obtain ⟨U, hx, s, rfl⟩ := (sectionsSheaf p).presheaf.germ_exist x a
  change evaluateSectionGerm q (GermSpace.map (sectionsMap f hf hbase)
    (GermSpace.chartMap U s ⟨x, hx⟩)) =
      f (evaluateSectionGerm p (GermSpace.chartMap U s ⟨x, hx⟩))
  rw [GermSpace.map_chartMap, evaluateSectionGerm_chartMap, evaluateSectionGerm_chartMap]
  rfl

/-- The section-to-germ morphism of sheaves.

Math Workspace anchor: h-e67e7df3ea28e874 -/
noncomputable def sheafToEtaleSections (S : X.Sheaf (Type u)) :
    S ⟶ sectionsSheaf (GermSpace.point : GermSpace S.presheaf → X) :=
  ObjectProperty.homMk (GermSpace.toSections S.presheaf)

/-- A sheaf is isomorphic to the sheaf of continuous sections of its germ-space projection.

Math Workspace anchor: h-e67e7df3ea28e874 -/
theorem isIso_sheafToEtaleSections (S : X.Sheaf (Type u)) : IsIso (sheafToEtaleSections S) :=
  (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (sheafToEtaleSections S)).mpr
    (fun x => (CategoryTheory.isIso_iff_bijective _).mpr
      (GermSpace.toSections_stalk_bijective S.presheaf x))

/-- The object condition defining the full subcategory of local homeomorphisms to `X`.

Math Workspace anchor: h-e67e7df3ea28e874 -/
def etaleProperty (X : TopCat.{u}) : ObjectProperty (Over X) :=
  fun p => IsLocalHomeomorph p.hom

/-- Local homeomorphisms to the base with continuous maps over the base as morphisms.

Math Workspace anchor: h-e67e7df3ea28e874 -/
abbrev EtaleOver (X : TopCat.{u}) := (etaleProperty X).FullSubcategory

/-- The germ-space functor from sheaves of types to local homeomorphisms over the base.

Math Workspace anchor: h-e67e7df3ea28e874 -/
noncomputable def germSpaceFunctor (X : TopCat.{u}) :
    X.Sheaf (Type u) ⥤ EtaleOver X where
  obj S := ⟨Over.mk (TopCat.ofHom ⟨GermSpace.point, GermSpace.continuous_point S.presheaf⟩),
    GermSpace.isLocalHomeomorph_point S.presheaf⟩
  map f := ObjectProperty.homMk (Over.homMk
    (TopCat.ofHom ⟨GermSpace.map f.1, GermSpace.continuous_map f.1⟩) (TopCat.ext fun _ => rfl))
  map_id S := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact TopCat.ext (GermSpace.map_id_apply (F := S.presheaf))
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact TopCat.ext (GermSpace.map_comp_apply f.1 g.1)

/-- The continuous-section functor from local homeomorphisms to sheaves of types.

Math Workspace anchor: h-e67e7df3ea28e874 -/
def sectionsFunctor (X : TopCat.{u}) : EtaleOver X ⥤ X.Sheaf (Type u) where
  obj p := sectionsSheaf p.obj.hom
  map {p q} f := ObjectProperty.homMk (sectionsMap (p := p.obj.hom) (q := q.obj.hom)
    f.hom.left f.hom.left.hom.continuous
    (fun e => congrArg (fun g : p.obj.left ⟶ X => g e) (Over.w f.hom)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The natural isomorphism identifying a sheaf with the sections of its germ projection.

Math Workspace anchor: h-e67e7df3ea28e874 -/
noncomputable def sheafEtaleUnit (X : TopCat.{u}) :
    𝟭 (X.Sheaf (Type u)) ≅ germSpaceFunctor X ⋙ sectionsFunctor X :=
  NatIso.ofComponents (fun S => by
    letI : IsIso (sheafToEtaleSections S) := isIso_sheafToEtaleSections S
    exact (asIso (sheafToEtaleSections S) :
      S ≅ sectionsSheaf (GermSpace.point : GermSpace S.presheaf → X))) (fun f => by
      apply ObjectProperty.hom_ext
      exact (GermSpace.toSections_naturality f.1).symm)

/-- The evaluation isomorphism in the category over the base.

Math Workspace anchor: h-e67e7df3ea28e874 -/
noncomputable def etaleEvaluationIso (p : EtaleOver X) :
    (germSpaceFunctor X).obj ((sectionsFunctor X).obj p) ≅ p := by
  refine ObjectProperty.isoMk (etaleProperty X) (Over.isoMk
    (TopCat.isoOfHomeo (sectionGermHomeomorph (p := p.obj.hom) p.property)) ?_)
  apply TopCat.ext
  intro z
  exact projection_evaluateSectionGerm p.obj.hom z

/-- The natural evaluation isomorphism for local homeomorphisms over the base.

Math Workspace anchor: h-e67e7df3ea28e874 -/
noncomputable def sheafEtaleCounit (X : TopCat.{u}) :
    sectionsFunctor X ⋙ germSpaceFunctor X ≅ 𝟭 (EtaleOver X) :=
  NatIso.ofComponents etaleEvaluationIso (fun {p q} f => by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    apply TopCat.ext
    intro z
    change evaluateSectionGerm q.obj.hom
        (GermSpace.map ((sectionsFunctor X).map f).1 z) =
      f.hom.left (evaluateSectionGerm p.obj.hom z)
    exact evaluateSectionGerm_naturality f.hom.left f.hom.left.hom.continuous
      (fun e => congrArg (fun g : p.obj.left ⟶ X => g e) (Over.w f.hom)) z)

/-- The category of sheaves of types is equivalent to local homeomorphisms over the base,
using the actual germ-space and continuous-section constructions.

Math Workspace anchor: h-e67e7df3ea28e874 -/
noncomputable def sheafEtaleEquivalence (X : TopCat.{u}) :
    X.Sheaf (Type u) ≌ EtaleOver X where
  functor := germSpaceFunctor X
  inverse := sectionsFunctor X
  unitIso := sheafEtaleUnit X
  counitIso := sheafEtaleCounit X
  functor_unitIso_comp S := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    apply TopCat.ext
    intro z
    change evaluateSectionGerm (GermSpace.point : GermSpace S.presheaf → X)
        (GermSpace.map (GermSpace.toSections S.presheaf) z) = z
    exact GermSpace.evaluate_map_toSections S.presheaf z

end MathLibrary.SheafTheory
