import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Extension by zero along an open inclusion -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}} {U : Opens X}

private abbrev openImage (F : ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u}) :=
  (TopCat.Sheaf.pushforward AddCommGrpCat U.inclusion').obj F

/-- A section on the intersection with the open subspace vanishes locally at every point
of its complement in the ambient open.

Math Workspace anchor: h-7e9793e7073f1054 -/
def vanishesNearOpenComplement
    (F : ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u})
    {V : Opens X} (s : (openImage F).presheaf.obj (op V)) : Prop :=
  ∀ x ∈ V, x ∉ U → ∃ (W : Opens X) (_ : x ∈ W) (i : W ⟶ V),
    (openImage F).presheaf.map i.op s = 0

private theorem restriction_zero_of_restriction_zero
    (F : X.Presheaf AddCommGrpCat.{u}) {T W V : Opens X}
    (i : T ⟶ W) (j : W ⟶ V) {s : F.obj (op V)} (h : F.map j.op s = 0) :
    F.map (i ≫ j).op s = 0 := by
  rw [op_comp, F.map_comp, ConcreteCategory.comp_apply, h, map_zero]

private theorem vanishesNearOpenComplement_res
    (F : ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u})
    {W V : Opens X} (i : W ⟶ V) {s : (openImage F).presheaf.obj (op V)}
    (hs : vanishesNearOpenComplement F s) :
    vanishesNearOpenComplement F ((openImage F).presheaf.map i.op s) := by
  intro x hx hxU
  obtain ⟨T, hxT, j, hj⟩ := hs x (i.le hx) hxU
  let a : W ⊓ T ⟶ W := Opens.infLELeft W T
  let b : W ⊓ T ⟶ T := Opens.infLERight W T
  refine ⟨W ⊓ T, ⟨hx, hxT⟩, a, ?_⟩
  have he : a ≫ i = b ≫ j := Subsingleton.elim _ _
  let P := (openImage F).presheaf
  change P.map a.op (P.map i.op s) = 0
  rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp, he]
  exact restriction_zero_of_restriction_zero P b j hj

/-- The group of sections entering the textbook's extension by zero on an ambient open.

Math Workspace anchor: h-7e9793e7073f1054 -/
def openExtensionByZeroSections
    (F : ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u}) (V : Opens X) :
    AddSubgroup ((openImage F).presheaf.obj (op V)) where
  carrier := {s | vanishesNearOpenComplement F s}
  zero_mem' := by
    intro x hx hxU
    exact ⟨V, hx, 𝟙 V, map_zero _⟩
  add_mem' {s t} hs ht := by
    intro x hx hxU
    obtain ⟨S, hxS, i, hi⟩ := hs x hx hxU
    obtain ⟨T, hxT, j, hj⟩ := ht x hx hxU
    let a := Opens.infLELeft S T
    let b := Opens.infLERight S T
    let P := (openImage F).presheaf
    have e : a ≫ i = b ≫ j := Subsingleton.elim _ _
    refine ⟨S ⊓ T, ⟨hxS, hxT⟩, a ≫ i, ?_⟩
    change P.map (a ≫ i).op (s + t) = 0
    rw [map_add, restriction_zero_of_restriction_zero P a i hi, e,
      restriction_zero_of_restriction_zero P b j hj, zero_add]
  neg_mem' {s} hs := by
    intro x hx hxU
    obtain ⟨T, hxT, i, hi⟩ := hs x hx hxU
    refine ⟨T, hxT, i, ?_⟩
    rw [map_neg, hi, neg_zero]

/-- Zero-near-complement sections form an additive presheaf under ordinary restriction.

Math Workspace anchor: h-7e9793e7073f1054 -/
def openExtensionByZeroPresheaf
    (F : ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u}) :
    X.Presheaf AddCommGrpCat.{u} where
  obj V := AddCommGrpCat.of (openExtensionByZeroSections F V.unop)
  map i := AddCommGrpCat.ofHom
    { toFun := fun s => ⟨(openImage F).presheaf.map i s.1,
        vanishesNearOpenComplement_res F i.unop s.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' s t := Subtype.ext (map_add _ s.1 t.1) }
  map_id V := by
    apply AddCommGrpCat.ext
    intro s
    apply Subtype.ext
    change (openImage F).presheaf.map (𝟙 V) s.1 = s.1
    rw [CategoryTheory.Functor.map_id (openImage F).presheaf V]
    rfl
  map_comp i j := by
    apply AddCommGrpCat.ext
    intro s
    apply Subtype.ext
    change (openImage F).presheaf.map (i ≫ j) s.1 =
      (openImage F).presheaf.map j ((openImage F).presheaf.map i s.1)
    rw [Functor.map_comp, ConcreteCategory.comp_apply]

/-- Extension by zero is a sheaf, since the defining vanishing condition is local and
there is unique gluing in the ordinary direct image.

Math Workspace anchor: h-7e9793e7073f1054 -/
def openExtensionByZero
    (F : ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u}) :
    X.Sheaf AddCommGrpCat.{u} := by
  let P := (openImage F).presheaf
  refine ⟨openExtensionByZeroPresheaf F, ?_⟩
  refine (Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr ?_
  intro ι V sf hsf
  let raw (i : ι) : P.obj (op (V i)) := (sf i : openExtensionByZeroSections F (V i)).1
  have hc : P.IsCompatible V raw := fun i j => congrArg Subtype.val (hsf i j)
  obtain ⟨s, hs, hu⟩ := (openImage F).existsUnique_gluing V raw hc
  have hzero : vanishesNearOpenComplement F s := by
    intro x hx hxU
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    obtain ⟨W, hxW, j, hj⟩ := (sf i : openExtensionByZeroSections F (V i)).2 x hi hxU
    refine ⟨W, hxW, j ≫ Opens.leSupr V i, ?_⟩
    change P.map (j ≫ Opens.leSupr V i).op s = 0
    rw [op_comp, P.map_comp, ConcreteCategory.comp_apply, hs i]
    exact hj
  refine ⟨⟨s, hzero⟩, fun i => Subtype.ext (hs i), ?_⟩
  intro t ht
  change openExtensionByZeroSections F (iSup V) at t
  exact Subtype.ext (hu t.1 (fun i => congrArg Subtype.val (ht i)))

/-- Forgetting the vanishing condition maps the extension by zero to the direct image.

Math Workspace anchor: h-7e9793e7073f1054 -/
def openExtensionByZeroInclusion
    (F : ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u}) :
    (openExtensionByZero F).presheaf ⟶ (openImage F).presheaf where
  app V := AddCommGrpCat.ofHom (openExtensionByZeroSections F V.unop).subtype
  naturality _ _ _ := by
    apply AddCommGrpCat.ext
    intro s
    rfl

/-- On ambient opens contained in the subspace, all direct image sections are allowed.

Math Workspace anchor: h-7e9793e7073f1054 -/
def openExtensionByZeroSectionsIso
    (F : ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u}) (V : Opens X) (h : V ≤ U) :
    (openExtensionByZero F).presheaf.obj (op V) ≅ (openImage F).presheaf.obj (op V) where
  hom := (openExtensionByZeroInclusion F).app (op V)
  inv := AddCommGrpCat.ofHom
    { toFun := fun s => ⟨s, fun x hx hn => (hn (h hx)).elim⟩
      map_zero' := Subtype.ext rfl
      map_add' _ _ := Subtype.ext rfl }
  hom_inv_id := by
    apply AddCommGrpCat.ext
    intro s
    rfl
  inv_hom_id := by
    apply AddCommGrpCat.ext
    intro s
    rfl

/-- Restriction to the open subspace recovers the original presheaf by a natural isomorphism.

Math Workspace anchor: h-7e9793e7073f1054 -/
def openExtensionByZeroRestrictionIso
    (F : ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u}) :
    U.isOpenEmbedding.functor.op ⋙ (openExtensionByZero F).presheaf ≅ F.presheaf := by
  let L := U.isOpenEmbedding.functor
  let unitIso : L.op ⋙ (Opens.map U.inclusion').op ≅ 𝟭 _ :=
    NatIso.ofComponents (fun V => eqToIso (congrArg op (Opens.map_functor_eq V.unop)))
      (by intros; subsingleton)
  let e : L.op ⋙ (openExtensionByZero F).presheaf ≅ L.op ⋙ (openImage F).presheaf :=
    NatIso.ofComponents
      (fun V => openExtensionByZeroSectionsIso F (L.obj V.unop)
        (by
          rintro _ ⟨x, _, rfl⟩
          exact x.2))
      (fun i => (openExtensionByZeroInclusion F).naturality (L.op.map i))
  let e' : L.op ⋙ ((Opens.map U.inclusion').op ⋙ F.presheaf) ≅ F.presheaf :=
    (Functor.associator L.op (Opens.map U.inclusion').op F.presheaf).symm ≪≫
      Functor.isoWhiskerRight unitIso F.presheaf ≪≫
      Functor.leftUnitor F.presheaf
  exact e ≪≫ e'

/-- The ordinary inverse image of the extension by zero recovers the original sheaf.

Math Workspace anchor: h-7e9793e7073f1054 -/
def openExtensionByZeroPullbackIso
    (F : ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u}) :
    (TopCat.Sheaf.pullback AddCommGrpCat U.inclusion').obj (openExtensionByZero F) ≅ F :=
  (U.isOpenEmbedding.sheafPullbackIso AddCommGrpCat).app (openExtensionByZero F) ≪≫
    (fullyFaithfulSheafToPresheaf _ _).preimageIso (openExtensionByZeroRestrictionIso F)

/-- Every germ of the extension by zero at a point of the complement is zero.

Math Workspace anchor: h-7e9793e7073f1054 -/
theorem openExtensionByZero_stalk_eq_zero
    (F : ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u}) {x : X} (hx : x ∉ U)
    (s : (openExtensionByZero F).presheaf.stalk x) : s = 0 := by
  let P := (openExtensionByZero F).presheaf
  obtain ⟨V, hxV, t, rfl⟩ := P.germ_exist x s
  change openExtensionByZeroSections F V at t
  obtain ⟨W, hxW, i, hi⟩ := t.2 x hxV hx
  have h : P.map i.op t = 0 := Subtype.ext hi
  rw [← P.germ_res_apply i x hxW, h, map_zero]

/-- The stalk of the extension by zero at a point outside the open subspace is a zero group.

Math Workspace anchor: h-7e9793e7073f1054 -/
theorem openExtensionByZero_isZero_stalk
    (F : ((Opens.toTopCat X).obj U).Sheaf AddCommGrpCat.{u}) {x : X} (hx : x ∉ U) :
    IsZero ((openExtensionByZero F).presheaf.stalk x) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply AddCommGrpCat.ext
  exact openExtensionByZero_stalk_eq_zero F hx

end

end MathLibrary.SheafTheory
