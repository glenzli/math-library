import MathLibrary.SheafTheory.EtaleBaseChange
import MathLibrary.SheafTheory.PullbackStalks
import Mathlib.Topology.Sheaves.Sheafify

/-! # Comparison of geometric inverse image with the categorical sheaf inverse image -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

universe u

variable {X Y : TopCat.{u}}

/-- A section on the target pulls back to the section of its germs over the inverse image open.

Math Workspace anchor: h-464cf5d168ad2b4c -/
noncomputable def geometricPullbackUnit (f : X ⟶ Y) (G : Y.Sheaf (Type u)) :
    G ⟶ (TopCat.Sheaf.pushforward (Type u) f).obj ((geometricInverseImage f).obj G) :=
  ObjectProperty.homMk
    { app V s := by
        let U := (Opens.map f).obj V.unop
        let k : U → V.unop := fun x => ⟨f x.1, x.2⟩
        have hk : Continuous k := (f.hom.continuous.comp continuous_subtype_val).subtype_mk _
        exact ⟨fun x => ⟨⟨(x.1, GermSpace.chartMap V.unop s (k x)), rfl⟩, rfl⟩,
          (continuous_subtype_val.prodMk
            ((GermSpace.continuous_chartMap V.unop s).comp hk)).subtype_mk _⟩
      naturality V W i := by
        funext s
        apply ContinuousSection.ext
        intro x
        apply Subtype.ext
        change (x.1, GermSpace.chartMap W.unop (G.presheaf.map i s) ⟨f x.1, x.2⟩) =
          (x.1, GermSpace.chartMap V.unop s ⟨f x.1, i.unop.le x.2⟩)
        exact Prod.ext rfl (congrArg (GermSpace.mk (f x.1))
          (G.presheaf.germ_res_apply i.unop (f x.1) x.2 s)) }

/-- Pullback of original sections into the geometric inverse image is natural in the sheaf.

Math Workspace anchor: h-464cf5d168ad2b4c -/
theorem geometricPullbackUnit_naturality (f : X ⟶ Y) {G G' : Y.Sheaf (Type u)} (φ : G ⟶ G') :
    φ ≫ geometricPullbackUnit f G' =
      geometricPullbackUnit f G ≫ (TopCat.Sheaf.pushforward (Type u) f).map
        ((geometricInverseImage f).map φ) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V s
  apply ContinuousSection.ext
  intro x
  apply Subtype.ext
  change (x.1, GermSpace.chartMap V.unop (φ.1.app V s) ⟨f x.1, x.2⟩) =
    (x.1, GermSpace.map φ.1 (GermSpace.chartMap V.unop s ⟨f x.1, x.2⟩))
  exact Prod.ext rfl (GermSpace.map_chartMap φ.1 V.unop s ⟨f x.1, x.2⟩).symm

/-- The presheaf inverse image maps to the continuous sections of the pulled back germ space.

Math Workspace anchor: h-464cf5d168ad2b4c -/
noncomputable def presheafPullbackToGeometric (f : X ⟶ Y) (G : Y.Sheaf (Type u)) :
    ((Presheaf.pullback (Type u) f).obj G.presheaf) ⟶ ((geometricInverseImage f).obj G).presheaf :=
  ((Presheaf.pullbackPushforwardAdjunction (Type u) f).homEquiv _ _).symm
    (geometricPullbackUnit f G).1

/-- The comparison from the presheaf inverse image sends pulled-back sections to their
geometric sections.

Math Workspace anchor: h-464cf5d168ad2b4c -/
theorem presheafPullbackToGeometric_fac (f : X ⟶ Y) (G : Y.Sheaf (Type u)) :
    (Presheaf.pullbackPushforwardAdjunction (Type u) f).unit.app G.presheaf ≫
      (Presheaf.pushforward (Type u) f).map (presheafPullbackToGeometric f G) =
      (geometricPullbackUnit f G).1 := by
  let adj := Presheaf.pullbackPushforwardAdjunction (Type u) f
  exact (adj.homEquiv_unit _ _ (presheafPullbackToGeometric f G)).symm.trans
    ((adj.homEquiv _ _).apply_symm_apply (geometricPullbackUnit f G).1)

/-- The comparison out of the presheaf inverse image commutes with sheaf morphisms.

Math Workspace anchor: h-464cf5d168ad2b4c -/
theorem presheafPullbackToGeometric_naturality (f : X ⟶ Y) {G G' : Y.Sheaf (Type u)} (φ : G ⟶ G') :
    (Presheaf.pullback (Type u) f).map φ.1 ≫ presheafPullbackToGeometric f G' =
      presheafPullbackToGeometric f G ≫ ((geometricInverseImage f).map φ).1 := by
  let adj := Presheaf.pullbackPushforwardAdjunction (Type u) f
  apply (adj.homEquiv G.presheaf ((geometricInverseImage f).obj G').presheaf).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  have hG : (adj.homEquiv G.presheaf ((geometricInverseImage f).obj G).presheaf)
      (presheafPullbackToGeometric f G) = (geometricPullbackUnit f G).1 :=
    (adj.homEquiv _ _).apply_symm_apply _
  have hG' : (adj.homEquiv G'.presheaf ((geometricInverseImage f).obj G').presheaf)
      (presheafPullbackToGeometric f G') = (geometricPullbackUnit f G').1 :=
    (adj.homEquiv _ _).apply_symm_apply _
  exact (congrArg (fun z => φ.1 ≫ z) hG').trans
    ((congrArg (fun z => z.1) (geometricPullbackUnit_naturality f φ)).trans
      (congrArg (fun z => z ≫ (Presheaf.pushforward (Type u) f).map
        ((geometricInverseImage f).map φ).1) hG.symm))

/-- The fiber of a pulled back space at `x` is the original fiber at `f x`.

Math Workspace anchor: h-464cf5d168ad2b4c -/
def etaleBaseChangeFiberEquiv {E : Type u} (f : X → Y) (p : E → Y) (x : X) :
    {z : EtaleFiberProduct f p // etaleBaseChangeProjection f p z = x} ≃
      {e : E // p e = f x} where
  toFun z := ⟨z.1.1.2, z.1.2.symm.trans (congrArg f z.2)⟩
  invFun e := ⟨⟨(x, e.1), e.2.symm⟩, rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext z.2.symm rfl))
  right_inv _ := rfl

/-- For the geometric inverse image, evaluating a stalk identifies it with the original
stalk over the image of its point.

Math Workspace anchor: h-464cf5d168ad2b4c -/
noncomputable def geometricInverseImageStalkEquiv (f : X ⟶ Y) (G : Y.Sheaf (Type u)) (x : X) :
    ((geometricInverseImage f).obj G).presheaf.stalk x ≃ G.presheaf.stalk (f x) :=
  let p : GermSpace G.presheaf → Y := GermSpace.point
  let q := etaleBaseChangeProjection f p
  (Equiv.ofBijective (TopCat.stalkToFiber (continuousSectionPredicate q) x)
    (sectionStalkToFiber_bijective
      (isLocalHomeomorph_etaleBaseChangeProjection f.hom.continuous
        (GermSpace.isLocalHomeomorph_point G.presheaf)) x)).trans
      ((etaleBaseChangeFiberEquiv f p x).trans (GermSpace.stalkEquivFiber G.presheaf (f x)).symm)

/-- The stalk comparison sends the pullback of a section germ to its original germ.

Math Workspace anchor: h-464cf5d168ad2b4c -/
theorem geometricInverseImageStalkEquiv_germ_unit (f : X ⟶ Y) (G : Y.Sheaf (Type u))
    (V : Opens Y) (x : X) (hx : f x ∈ V) (s : G.presheaf.obj (op V)) :
    geometricInverseImageStalkEquiv f G x
      (((geometricInverseImage f).obj G).presheaf.germ ((Opens.map f).obj V) x hx
        ((geometricPullbackUnit f G).1.app (op V) s)) = G.presheaf.germ V (f x) hx s := by
  let p : GermSpace G.presheaf → Y := GermSpace.point
  let q := etaleBaseChangeProjection f p
  let e := (etaleBaseChangeFiberEquiv f p x).trans (GermSpace.stalkEquivFiber G.presheaf (f x)).symm
  change e (TopCat.stalkToFiber (continuousSectionPredicate q) x
    ((sectionsSheaf q).presheaf.germ ((Opens.map f).obj V) x hx
      ((geometricPullbackUnit f G).1.app (op V) s))) = _
  exact congrArg e (TopCat.stalkToFiber_germ (continuousSectionPredicate q)
    ((Opens.map f).obj V) x hx ((geometricPullbackUnit f G).1.app (op V) s))

/-- Inverse image comparison, followed by evaluation, recovers the original germ.

Math Workspace anchor: h-464cf5d168ad2b4c -/
theorem geometricInverseImageStalkEquiv_comparison (f : X ⟶ Y) (G : Y.Sheaf (Type u)) (x : X)
    (a : G.presheaf.stalk (f x)) :
    geometricInverseImageStalkEquiv f G x
      ((Presheaf.stalkFunctor (Type u) x).map (presheafPullbackToGeometric f G)
        ((Presheaf.stalkPullbackIso (Type u) f G.presheaf x).hom a)) = a := by
  let adj := Presheaf.pullbackPushforwardAdjunction (Type u) f
  let T := Presheaf.stalkFunctor (Type u) x
  let j := (Presheaf.stalkPullbackIso (Type u) f G.presheaf x).toEquiv
  let e := geometricInverseImageStalkEquiv f G x
  let c := presheafPullbackToGeometric f G
  obtain ⟨V, hx, s, rfl⟩ := G.presheaf.germ_exist (f x) a
  let U := (Opens.map f).obj V
  have h₁ : j (G.presheaf.germ V (f x) hx s) =
      ((Presheaf.pullback (Type u) f).obj G.presheaf).germ U x hx
        ((adj.unit.app G.presheaf).app (op V) s) :=
    congrFun (Presheaf.germ_stalkPullbackHom (Type u) f G.presheaf x V hx) s
  have h₂ := Presheaf.stalkFunctor_map_germ_apply U x hx c ((adj.unit.app G.presheaf).app (op V) s)
  have h₃ : c.app (op U) ((adj.unit.app G.presheaf).app (op V) s) =
      (geometricPullbackUnit f G).1.app (op V) s :=
    congrArg (fun θ => θ.app (op V) s) (presheafPullbackToGeometric_fac f G)
  exact (congrArg (fun a' => e (T.map c a')) h₁).trans ((congrArg e h₂).trans
    ((congrArg (fun t => e (((geometricInverseImage f).obj G).presheaf.germ U x hx t)) h₃).trans
      (geometricInverseImageStalkEquiv_germ_unit f G V x hx s)))

/-- The presheaf comparison is an isomorphism on stalks.

Math Workspace anchor: h-464cf5d168ad2b4c -/
theorem presheafPullbackToGeometric_stalk_bijective (f : X ⟶ Y) (G : Y.Sheaf (Type u)) (x : X) :
    Function.Bijective ((Presheaf.stalkFunctor (Type u) x).map (presheafPullbackToGeometric f G)) := by
  let T := Presheaf.stalkFunctor (Type u) x
  let j := (Presheaf.stalkPullbackIso (Type u) f G.presheaf x).toEquiv
  let e := geometricInverseImageStalkEquiv f G x
  let c := presheafPullbackToGeometric f G
  have hcomp : e ∘ (T.map c ∘ j) = id :=
    funext (geometricInverseImageStalkEquiv_comparison f G x)
  have hbij : Function.Bijective (e ∘ (T.map c ∘ j)) :=
    hcomp.symm ▸ Function.bijective_id
  exact (Function.Bijective.of_comp_iff _ j.bijective).mp
    ((Function.Bijective.of_comp_iff' e.bijective _).mp hbij)

/-- Evaluation of a stalk of the geometric pullback commutes with morphisms of sheaves.

Math Workspace anchor: h-464cf5d168ad2b4c -/
theorem geometricInverseImageStalkEquiv_naturality (f : X ⟶ Y) {G H : Y.Sheaf (Type u)}
    (φ : G ⟶ H) (x : X) (s : ((geometricInverseImage f).obj G).presheaf.stalk x) :
    geometricInverseImageStalkEquiv f H x
        ((Presheaf.stalkFunctor (Type u) x).map ((geometricInverseImage f).map φ).1 s) =
      (Presheaf.stalkFunctor (Type u) (f x)).map φ.1 (geometricInverseImageStalkEquiv f G x s) := by
  let T := Presheaf.stalkFunctor (Type u) x
  let S := Presheaf.stalkFunctor (Type u) (f x)
  let jG := (Presheaf.stalkPullbackIso (Type u) f G.presheaf x).toEquiv
  let jH := (Presheaf.stalkPullbackIso (Type u) f H.presheaf x).toEquiv
  let cG := presheafPullbackToGeometric f G
  let cH := presheafPullbackToGeometric f H
  let eH := geometricInverseImageStalkEquiv f H x
  let Pφ := (Presheaf.pullback (Type u) f).map φ.1
  let Qφ := ((geometricInverseImage f).map φ).1
  have hsurj : Function.Surjective (T.map cG ∘ jG) :=
    (presheafPullbackToGeometric_stalk_bijective f G x).2.comp jG.surjective
  obtain ⟨a, rfl⟩ := hsurj s
  have hcompare : T.map cG ≫ T.map Qφ = T.map Pφ ≫ T.map cH :=
    (T.map_comp cG Qφ).symm.trans
      ((congrArg T.map (presheafPullbackToGeometric_naturality f φ).symm).trans
        (T.map_comp Pφ cH))
  have hpull : T.map Pφ (jG a) = jH (S.map φ.1 a) :=
    (congrFun ((presheafPullbackStalkNatIso (Type u) f x).hom.naturality φ.1) a).symm
  exact (congrArg eH (congrFun hcompare (jG a))).trans
    ((congrArg (fun z => eH (T.map cH z)) hpull).trans
      ((geometricInverseImageStalkEquiv_comparison f H x (S.map φ.1 a)).trans
        (congrArg (S.map φ.1) (geometricInverseImageStalkEquiv_comparison f G x a).symm)))

/-- Evaluation gives the natural stalk isomorphism for the geometric inverse image.

Math Workspace anchor: h-464cf5d168ad2b4c -/
noncomputable def geometricInverseImageStalkNatIso (f : X ⟶ Y) (x : X) :
    geometricInverseImage f ⋙ TopCat.Sheaf.forget (Type u) X ⋙ Presheaf.stalkFunctor (Type u) x ≅
      TopCat.Sheaf.forget (Type u) Y ⋙ Presheaf.stalkFunctor (Type u) (f x) :=
  NatIso.ofComponents (fun G => (geometricInverseImageStalkEquiv f G x).toIso)
    (fun φ => funext (geometricInverseImageStalkEquiv_naturality f φ x))

/-- The sheafified presheaf comparison maps the categorical inverse image to the
geometric inverse image.

Math Workspace anchor: h-464cf5d168ad2b4c -/
noncomputable def sheafPullbackToGeometric (f : X ⟶ Y) (G : Y.Sheaf (Type u)) :
    (presheafToSheaf (Opens.grothendieckTopology X) (Type u)).obj
      ((Presheaf.pullback (Type u) f).obj G.presheaf) ⟶ (geometricInverseImage f).obj G :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) (Type u)).homEquiv _ _).symm
    (presheafPullbackToGeometric f G)

/-- Sheafifying the presheaf inverse image factors its comparison to the geometric inverse image.

Math Workspace anchor: h-464cf5d168ad2b4c -/
theorem sheafPullbackToGeometric_fac (f : X ⟶ Y) (G : Y.Sheaf (Type u)) :
    CategoryTheory.toSheafify (Opens.grothendieckTopology X)
      ((Presheaf.pullback (Type u) f).obj G.presheaf) ≫
        (sheafPullbackToGeometric f G).1 = presheafPullbackToGeometric f G := by
  let adj := sheafificationAdjunction (Opens.grothendieckTopology X) (Type u)
  let Q := (Presheaf.pullback (Type u) f).obj G.presheaf
  let H := (geometricInverseImage f).obj G
  have h : (adj.homEquiv Q H) (sheafPullbackToGeometric f G) =
      presheafPullbackToGeometric f G :=
    (adj.homEquiv Q H).apply_symm_apply (presheafPullbackToGeometric f G)
  exact (adj.homEquiv_unit Q H (sheafPullbackToGeometric f G)).symm.trans h

/-- The comparison of the inverse image constructions is an isomorphism.

Math Workspace anchor: h-464cf5d168ad2b4c -/
theorem isIso_sheafPullbackToGeometric (f : X ⟶ Y) (G : Y.Sheaf (Type u)) :
    IsIso (sheafPullbackToGeometric f G) := by
  apply (Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro x
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  let T := Presheaf.stalkFunctor (Type u) x
  let η := CategoryTheory.toSheafify (Opens.grothendieckTopology X)
    ((Presheaf.pullback (Type u) f).obj G.presheaf)
  have hη : IsIso (T.map η) :=
    Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (Type u) _
  apply (Function.Bijective.of_comp_iff _ ((CategoryTheory.isIso_iff_bijective _).mp hη)).mp
  change Function.Bijective (T.map η ≫ T.map (sheafPullbackToGeometric f G).1)
  have h : T.map η ≫ T.map (sheafPullbackToGeometric f G).1 =
      T.map (presheafPullbackToGeometric f G) :=
    (T.map_comp _ _).symm.trans (congrArg T.map (sheafPullbackToGeometric_fac f G))
  exact Eq.mpr (congrArg (fun k => Function.Bijective k) h)
    (presheafPullbackToGeometric_stalk_bijective f G x)

/-- The actual geometric inverse image is naturally isomorphic to the left adjoint
inverse image in Mathlib.

Math Workspace anchor: h-464cf5d168ad2b4c -/
noncomputable def geometricInverseImageIsoPullback (f : X ⟶ Y) :
    geometricInverseImage f ≅ TopCat.Sheaf.pullback (Type u) f := by
  let adj := sheafificationAdjunction (Opens.grothendieckTopology X) (Type u)
  let L := presheafToSheaf (Opens.grothendieckTopology X) (Type u)
  have e : TopCat.Sheaf.forget (Type u) Y ⋙ Presheaf.pullback (Type u) f ⋙ L ≅
      geometricInverseImage f :=
    NatIso.ofComponents (fun G => by
      let q := sheafPullbackToGeometric f G
      exact @asIso _ _ _ _ q (isIso_sheafPullbackToGeometric f G)) (fun {G H} φ => by
        apply (adj.homEquiv ((Presheaf.pullback (Type u) f).obj G.presheaf)
          ((geometricInverseImage f).obj H)).injective
        change (adj.homEquiv _ _) (L.map ((Presheaf.pullback (Type u) f).map φ.1) ≫
              sheafPullbackToGeometric f H) =
          (adj.homEquiv _ _) (sheafPullbackToGeometric f G ≫ (geometricInverseImage f).map φ)
        rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
        have hG : (adj.homEquiv _ _) (sheafPullbackToGeometric f G) =
            presheafPullbackToGeometric f G :=
          (adj.homEquiv _ _).apply_symm_apply _
        have hH : (adj.homEquiv _ _) (sheafPullbackToGeometric f H) =
            presheafPullbackToGeometric f H :=
          (adj.homEquiv _ _).apply_symm_apply _
        exact (congrArg (fun k => (Presheaf.pullback (Type u) f).map φ.1 ≫ k) hH).trans
          ((presheafPullbackToGeometric_naturality f φ).trans
            (congrArg (fun k => k ≫ ((geometricInverseImage f).map φ).1) hG.symm)))
  exact ((TopCat.Sheaf.pullbackIso (Type u) f).trans e).symm

/-- The geometric inverse image is left adjoint to direct image.

Math Workspace anchor: h-464cf5d168ad2b4c -/
noncomputable def geometricPullbackPushforwardAdjunction (f : X ⟶ Y) :
    geometricInverseImage f ⊣ TopCat.Sheaf.pushforward (Type u) f :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) f).ofNatIsoLeft
    (geometricInverseImageIsoPullback f).symm

end MathLibrary.SheafTheory
