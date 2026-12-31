import MathLibrary.SheafTheory.SheafEtaleEquivalence

/-! # The product description of the germ space of locally constant functions -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace Topology

universe u

variable {X A : TopCat.{u}}

/-- A presheaf isomorphism gives a homeomorphism between its germ spaces.

Math Workspace anchor: h-377e078ac17ba080 -/
noncomputable def germSpaceHomeomorphOfIso {F G : X.Presheaf (Type u)} (e : F ≅ G) :
    GermSpace F ≃ₜ GermSpace G where
  toFun := GermSpace.map e.hom
  invFun := GermSpace.map e.inv
  left_inv z := (GermSpace.map_comp_apply e.hom e.inv z).symm.trans
    ((congrArg (fun φ => GermSpace.map φ z) e.hom_inv_id).trans (GermSpace.map_id_apply z))
  right_inv z := (GermSpace.map_comp_apply e.inv e.hom z).symm.trans
    ((congrArg (fun φ => GermSpace.map φ z) e.inv_hom_id).trans (GermSpace.map_id_apply z))
  continuous_toFun := GermSpace.continuous_map e.hom
  continuous_invFun := GermSpace.continuous_map e.inv

/-- The projection from a product with a discrete space is a local homeomorphism.

Math Workspace anchor: h-377e078ac17ba080 -/
theorem isLocalHomeomorph_discrete_prod_fst [DiscreteTopology A] :
    IsLocalHomeomorph (Prod.fst : X × A → X) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro e
  let S : Set (X × A) := Prod.snd ⁻¹' {e.2}
  have hS : IsOpen S := (isOpen_discrete _).preimage continuous_snd
  let h : ↥S ≃ₜ X :=
    { toFun := fun y => y.1.1
      invFun := fun x => ⟨(x, e.2), rfl⟩
      left_inv := fun y => Subtype.ext (Prod.ext rfl (show y.1.2 = e.2 from y.2).symm)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _ }
  exact ⟨S, hS.mem_nhds rfl, h.isOpenEmbedding⟩

/-- Continuous functions to the second factor parameterize continuous sections of the
first projection over each open set.

Math Workspace anchor: h-377e078ac17ba080 -/
def productSectionEquiv (U : Opens X) :
    ((Opens.toTopCat X).obj U ⟶ A) ≃ ContinuousSection (Prod.fst : X × A → X) U where
  toFun f := ⟨fun x => ⟨(x.1, f x), rfl⟩, continuous_subtype_val.prodMk f.hom.continuous⟩
  invFun s := TopCat.ofHom ⟨fun x => (s.toFun x).2, continuous_snd.comp s.continuous⟩
  left_inv _ := TopCat.ext (fun _ => rfl)
  right_inv s := ContinuousSection.ext (fun x => Prod.ext (s.1 x).2.symm rfl)

/-- Pairing a continuous function with the coordinate is natural under restriction.

Math Workspace anchor: h-377e078ac17ba080 -/
def productSectionsIso (X A : TopCat.{u}) :
    TopCat.presheafToTop X A ≅ (sectionsSheaf (Prod.fst : X × A → X)).presheaf :=
  NatIso.ofComponents (fun U => (productSectionEquiv (A := A) U.unop).toIso)
    (fun _ => rfl)

/-- For a discrete target, evaluation identifies the space of germs with the product.

Math Workspace anchor: h-377e078ac17ba080 -/
noncomputable def discreteGermHomeomorph (X A : TopCat.{u}) [DiscreteTopology A] :
    GermSpace (TopCat.presheafToTop X A) ≃ₜ (X × A) :=
  (germSpaceHomeomorphOfIso (productSectionsIso X A)).trans
    (sectionGermHomeomorph isLocalHomeomorph_discrete_prod_fst)

/-- The germ-space homeomorphism is over the original base.

Math Workspace anchor: h-377e078ac17ba080 -/
theorem discreteGermHomeomorph_fst [DiscreteTopology A]
    (z : GermSpace (TopCat.presheafToTop X A)) :
    (discreteGermHomeomorph X A z).1 = z.point :=
  projection_evaluateSectionGerm (Prod.fst : X × A → X)
    (GermSpace.map (productSectionsIso X A).hom z)

/-- The homeomorphism sends the germ of a function to its base point and its value.

Math Workspace anchor: h-377e078ac17ba080 -/
theorem discreteGermHomeomorph_chartMap [DiscreteTopology A]
    (U : Opens X) (s : (Opens.toTopCat X).obj U ⟶ A) (x : U) :
    discreteGermHomeomorph X A (GermSpace.chartMap (F := TopCat.presheafToTop X A) U s x) =
      (x.1, s x) := by
  change evaluateSectionGerm (Prod.fst : X × A → X)
    (GermSpace.map (productSectionsIso X A).hom (GermSpace.chartMap U s x)) = _
  rw [GermSpace.map_chartMap, evaluateSectionGerm_chartMap]
  rfl

/-- In the discrete product, a section chart is the union of its fibers times the
corresponding singleton values.

Math Workspace anchor: h-377e078ac17ba080 -/
theorem discreteGermHomeomorph_image_chart [DiscreteTopology A]
    (U : Opens X) (s : (Opens.toTopCat X).obj U ⟶ A) :
    discreteGermHomeomorph X A '' GermSpace.chart (F := TopCat.presheafToTop X A) U s =
      ⋃ a : A, ({x : X | ∃ hx : x ∈ U, s ⟨x, hx⟩ = a} ×ˢ {a}) := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [discreteGermHomeomorph_chartMap]
    exact Set.mem_iUnion.mpr ⟨s x, ⟨⟨x.2, rfl⟩, rfl⟩⟩
  · intro hz
    obtain ⟨a, ⟨⟨hx, hval⟩, ha⟩⟩ := Set.mem_iUnion.mp hz
    refine ⟨GermSpace.chartMap U s ⟨z.1, hx⟩, Set.mem_range_self _, ?_⟩
    rw [discreteGermHomeomorph_chartMap]
    exact Prod.ext rfl (hval.trans (show z.2 = a from ha).symm)

end MathLibrary.SheafTheory
