import Mathlib.CategoryTheory.Whiskering
import MathLibrary.SheafTheory.EtaleFiberProduct
import MathLibrary.SheafTheory.SheafEtaleEquivalence
import Mathlib.Topology.Sheaves.Functors

/-! # Geometric inverse image and composition of direct and inverse images -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace Topology

universe u

variable {X Y Z : TopCat.{u}} {E : Type u} [TopologicalSpace E]

/-- The projection to the source of a map along which a space is pulled back.

Math Workspace anchor: h-7e35a2de0be58914 -/
def etaleBaseChangeProjection (f : X → Y) (p : E → Y) : EtaleFiberProduct f p → X :=
  fun z => z.1.1

/-- The projection to the source of a base change is continuous.

Math Workspace anchor: h-7e35a2de0be58914 -/
theorem continuous_etaleBaseChangeProjection (f : X → Y) (p : E → Y) :
    Continuous (etaleBaseChangeProjection f p) :=
  continuous_fst.comp continuous_subtype_val

/-- A pullback along a continuous map of a local homeomorphism is a local homeomorphism.

Math Workspace anchor: h-7e35a2de0be58914 -/
theorem isLocalHomeomorph_etaleBaseChangeProjection {f : X → Y} {p : E → Y}
    (hf : Continuous f) (hp : IsLocalHomeomorph p) :
    IsLocalHomeomorph (etaleBaseChangeProjection f p) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro z
  obtain ⟨c, hc, hpc⟩ := hp z.1.2
  let W : Set (EtaleFiberProduct f p) := (fun y => y.1.2) ⁻¹' c.source
  let V : Set X := f ⁻¹' c.target
  have hW : IsOpen W := c.open_source.preimage (continuous_snd.comp continuous_subtype_val)
  have hV : IsOpen V := c.open_target.preimage hf
  have hc' : Continuous (fun x : ↥V => c.symm (f x.1)) :=
    continuousOn_iff_continuous_restrict.mp <|
      c.continuousOn_invFun.comp hf.continuousOn (fun _ hx => hx)
  let h : ↥W ≃ₜ ↥V :=
    { toFun := fun y => ⟨y.1.1.1,
        Eq.mpr (congrArg (fun a : Y => a ∈ c.target) (y.1.2.trans (congrFun hpc y.1.1.2)))
          (c.map_source y.2)⟩
      invFun := fun x => ⟨⟨(x.1, c.symm (f x.1)),
          ((congrFun hpc (c.symm (f x.1))).trans (c.right_inv x.2)).symm⟩,
        c.symm.map_source x.2⟩
      left_inv := fun y => Subtype.ext (Subtype.ext (Prod.ext rfl
        ((congrArg (fun b : Y => c.symm b) (y.1.2.trans (congrFun hpc y.1.1.2))).trans
          (c.left_inv y.2))))
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((continuous_etaleBaseChangeProjection f p).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.prodMk hc').subtype_mk _ |>.subtype_mk _ }
  exact ⟨W, hW.mem_nhds hc, hV.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding⟩

/-- The change-of-base map discards the redundant intermediate coordinate. Its inverse
inserts the image of the base point under the first map.

Math Workspace anchor: h-f68ad202ae05a71b -/
def iteratedEtaleBaseChangeHomeomorph (f : X → Y) (g : Y → Z) (p : E → Z)
    (hf : Continuous f) :
    EtaleFiberProduct f (etaleBaseChangeProjection g p) ≃ₜ EtaleFiberProduct (g ∘ f) p where
  toFun z := ⟨(z.1.1, z.1.2.1.2), (congrArg g z.2).trans z.1.2.2⟩
  invFun z := ⟨(z.1.1, ⟨(f z.1.1, z.1.2), z.2⟩), rfl⟩
  left_inv := fun z => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext z.2 rfl)))
  right_inv _ := rfl
  continuous_toFun := by
    have hX : Continuous (fun z : EtaleFiberProduct f (etaleBaseChangeProjection g p) => z.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hE : Continuous (fun z : EtaleFiberProduct f (etaleBaseChangeProjection g p) =>
        z.1.2.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    exact (hX.prodMk hE).subtype_mk _
  continuous_invFun := by
    have hX : Continuous (fun z : EtaleFiberProduct (g ∘ f) p => z.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hE : Continuous (fun z : EtaleFiberProduct (g ∘ f) p => z.1.2) :=
      continuous_snd.comp continuous_subtype_val
    exact (hX.prodMk (((hf.comp hX).prodMk hE).subtype_mk _)).subtype_mk _

/-- The homeomorphism of iterated pullbacks commutes with projection to the source.

Math Workspace anchor: h-f68ad202ae05a71b -/
theorem iteratedEtaleBaseChangeHomeomorph_over (f : X → Y) (g : Y → Z) (p : E → Z)
    (hf : Continuous f) (z : EtaleFiberProduct f (etaleBaseChangeProjection g p)) :
    etaleBaseChangeProjection (g ∘ f) p (iteratedEtaleBaseChangeHomeomorph f g p hf z) =
      etaleBaseChangeProjection f (etaleBaseChangeProjection g p) z := rfl

/-- A continuous map between spaces over the target acts on their base changes.

Math Workspace anchor: h-f68ad202ae05a71b -/
def etaleBaseChangeMap {D : Type u} {f : X → Y} {p : E → Y} {q : D → Y} (h : E → D)
    (hbase : ∀ e, q (h e) = p e) :
    EtaleFiberProduct f p → EtaleFiberProduct f q :=
  fun z => ⟨(z.1.1, h z.1.2), z.2.trans (hbase z.1.2).symm⟩

/-- The induced map on base changes is continuous when the original map is.

Math Workspace anchor: h-f68ad202ae05a71b -/
theorem continuous_etaleBaseChangeMap {D : Type u} [TopologicalSpace D]
    {f : X → Y} {p : E → Y} {q : D → Y} {h : E → D} (hh : Continuous h)
    (hbase : ∀ e, q (h e) = p e) : Continuous (etaleBaseChangeMap (f := f) h hbase) :=
  ((continuous_fst.comp continuous_subtype_val).prodMk
    (hh.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- Pullback of local homeomorphisms as a functor between the categories over the two bases.

Math Workspace anchor: h-f68ad202ae05a71b -/
def etaleBaseChangeFunctor (f : X ⟶ Y) : EtaleOver Y ⥤ EtaleOver X where
  obj p :=
    ⟨Over.mk (TopCat.ofHom ⟨etaleBaseChangeProjection f p.obj.hom,
      continuous_etaleBaseChangeProjection f p.obj.hom⟩),
        isLocalHomeomorph_etaleBaseChangeProjection f.hom.continuous p.property⟩
  map {p q} h := by
    have hbase (e : p.obj.left) : q.obj.hom (h.hom.left e) = p.obj.hom e :=
      ConcreteCategory.congr_hom (Over.w h.hom) e
    exact ObjectProperty.homMk (Over.homMk
      (TopCat.ofHom ⟨etaleBaseChangeMap (f := f) h.hom.left hbase,
        continuous_etaleBaseChangeMap h.hom.left.hom.continuous hbase⟩)
      (TopCat.ext fun _ => rfl))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Pulling back along a composite is naturally isomorphic to pulling back twice.

Math Workspace anchor: h-f68ad202ae05a71b -/
noncomputable def etaleBaseChangeCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    etaleBaseChangeFunctor (f ≫ g) ≅ etaleBaseChangeFunctor g ⋙ etaleBaseChangeFunctor f :=
  NatIso.ofComponents (fun p => ObjectProperty.isoMk (etaleProperty X) (Over.isoMk
    (TopCat.isoOfHomeo (iteratedEtaleBaseChangeHomeomorph f g p.obj.hom f.hom.continuous).symm)
    (TopCat.ext fun _ => rfl))) (fun h => by
      apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      exact TopCat.ext (fun _ => rfl))

/-- The inverse image obtained by pulling back the germ space and taking continuous sections.

Math Workspace anchor: h-7e35a2de0be58914 -/
noncomputable def geometricInverseImage (f : X ⟶ Y) : Y.Sheaf (Type u) ⥤ X.Sheaf (Type u) :=
  germSpaceFunctor Y ⋙ etaleBaseChangeFunctor f ⋙ sectionsFunctor X

/-- Geometric inverse image is compatible with composition of the maps of base spaces.

Math Workspace anchor: h-f68ad202ae05a71b -/
noncomputable def geometricInverseImageCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    geometricInverseImage (f ≫ g) ≅ geometricInverseImage g ⋙ geometricInverseImage f := by
  let A := germSpaceFunctor Z
  let B := etaleBaseChangeFunctor g
  let C := sectionsFunctor Y
  let D := germSpaceFunctor Y
  let E := etaleBaseChangeFunctor f
  let K := sectionsFunctor X
  have h : (B ⋙ C) ⋙ (D ⋙ E ⋙ K) ≅ (B ⋙ E) ⋙ K :=
    Functor.associator B C (D ⋙ E ⋙ K) ≪≫
      Functor.isoWhiskerLeft B ((Functor.associator C D (E ⋙ K)).symm ≪≫
        Functor.isoWhiskerRight (sheafEtaleCounit Y) (E ⋙ K) ≪≫ Functor.leftUnitor (E ⋙ K)) ≪≫
      (Functor.associator B E K).symm
  exact (Functor.associator A (B ⋙ C) (D ⋙ E ⋙ K) ≪≫
    Functor.isoWhiskerLeft A (h ≪≫ Functor.isoWhiskerRight (etaleBaseChangeCompIso f g).symm K)).symm

end MathLibrary.SheafTheory
