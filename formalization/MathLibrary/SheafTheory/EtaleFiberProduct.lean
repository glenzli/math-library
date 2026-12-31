import MathLibrary.SheafTheory.ContinuousSections
import MathLibrary.SheafTheory.PresheafGluing

/-! # Fiber products of local homeomorphisms and their continuous sections -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace Topology

universe u

variable {X : TopCat.{u}} {E D : Type u} [TopologicalSpace E] [TopologicalSpace D]

/-- The fiber product carries the subspace topology from the product of the two sources.

Math Workspace anchor: h-b22457dbe21c72d5 -/
abbrev EtaleFiberProduct (p : E → X) (q : D → X) :=
  {z : E × D // p z.1 = q z.2}

/-- The projection from the fiber product to the common base.

Math Workspace anchor: h-b22457dbe21c72d5 -/
def etaleFiberProductProjection (p : E → X) (q : D → X) :
    EtaleFiberProduct p q → X := fun z => p z.1.1

/-- The projection to the common base is continuous.

Math Workspace anchor: h-b22457dbe21c72d5 -/
theorem continuous_etaleFiberProductProjection {p : E → X} {q : D → X} (hp : Continuous p) :
    Continuous (etaleFiberProductProjection p q) :=
  hp.comp (continuous_fst.comp continuous_subtype_val)

/-- The fiber product over the base of two local homeomorphisms is a local homeomorphism.

Math Workspace anchor: h-b22457dbe21c72d5 -/
theorem isLocalHomeomorph_etaleFiberProductProjection {p : E → X} {q : D → X}
    (hp : IsLocalHomeomorph p) (hq : IsLocalHomeomorph q) :
    IsLocalHomeomorph (etaleFiberProductProjection p q) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro z
  obtain ⟨c, hc, hpc⟩ := hp z.1.1
  obtain ⟨d, hd, hqd⟩ := hq z.1.2
  let W : Set (EtaleFiberProduct p q) :=
    (fun y => y.1.1) ⁻¹' c.source ∩ (fun y => y.1.2) ⁻¹' d.source
  let V : Set X := c.target ∩ d.target
  have hW : IsOpen W :=
    (c.open_source.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (d.open_source.preimage (continuous_snd.comp continuous_subtype_val))
  have hV : IsOpen V := c.open_target.inter d.open_target
  have hc' : Continuous (fun x : ↥V => c.symm x.1) :=
    continuousOn_iff_continuous_restrict.mp (c.continuousOn_invFun.mono Set.inter_subset_left)
  have hd' : Continuous (fun x : ↥V => d.symm x.1) :=
    continuousOn_iff_continuous_restrict.mp (d.continuousOn_invFun.mono Set.inter_subset_right)
  let e : ↥W ≃ₜ ↥V :=
    { toFun := fun y => ⟨p y.1.1.1,
        ⟨Eq.mpr (congrArg (fun x : X => x ∈ c.target) (congrFun hpc y.1.1.1))
            (c.map_source y.2.1),
          Eq.mpr (congrArg (fun x : X => x ∈ d.target) (y.1.2.trans (congrFun hqd y.1.1.2)))
            (d.map_source y.2.2)⟩⟩
      invFun := fun x => ⟨⟨(c.symm x.1, d.symm x.1),
        ((congrFun hpc (c.symm x.1)).trans (c.right_inv x.2.1)).trans
          ((congrFun hqd (d.symm x.1)).trans (d.right_inv x.2.2)).symm⟩,
        ⟨c.symm.map_source x.2.1, d.symm.map_source x.2.2⟩⟩
      left_inv := by
        intro y
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · exact (congrArg (fun x : X => c.symm x) (congrFun hpc y.1.1.1)).trans
            (c.left_inv y.2.1)
        · exact (congrArg (fun x : X => d.symm x)
            (y.1.2.trans (congrFun hqd y.1.1.2))).trans (d.left_inv y.2.2)
      right_inv := fun x => Subtype.ext
        ((congrFun hpc (c.symm x.1)).trans (c.right_inv x.2.1))
      continuous_toFun := ((continuous_etaleFiberProductProjection hp.continuous).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := ((hc'.prodMk hd').subtype_mk _).subtype_mk _ }
  exact ⟨W, hW.mem_nhds ⟨hc, hd⟩, hV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding⟩

/-- Projecting and pairing give inverse descriptions of sections of the fiber product.

Math Workspace anchor: h-b22457dbe21c72d5 -/
def etaleFiberProductSectionEquiv (p : E → X) (q : D → X) (U : Opens X) :
    ContinuousSection (etaleFiberProductProjection p q) U ≃
      ContinuousSection p U × ContinuousSection q U where
  toFun s :=
    (⟨fun x => ⟨(s.toFun x).1.1, (s.1 x).2⟩,
        continuous_fst.comp (continuous_subtype_val.comp s.continuous)⟩,
      ⟨fun x => ⟨(s.toFun x).1.2, (s.toFun x).2.symm.trans (s.1 x).2⟩,
        continuous_snd.comp (continuous_subtype_val.comp s.continuous)⟩)
  invFun st :=
    ⟨fun x => ⟨⟨(st.1.toFun x, st.2.toFun x), (st.1.1 x).2.trans (st.2.1 x).2.symm⟩,
      (st.1.1 x).2⟩, (st.1.continuous.prodMk st.2.continuous).subtype_mk _⟩
  left_inv _ := ContinuousSection.ext (fun _ => Subtype.ext (Prod.ext rfl rfl))
  right_inv _ := rfl

/-- The section bijections of the fiber product commute with all restrictions.

Math Workspace anchor: h-b22457dbe21c72d5 -/
def etaleFiberProductSectionsIso (p : E → X) (q : D → X) :
    (sectionsSheaf (etaleFiberProductProjection p q)).presheaf ≅
      pointwiseProduct (sectionsSheaf p).presheaf (sectionsSheaf q).presheaf :=
  NatIso.ofComponents (fun U => (etaleFiberProductSectionEquiv p q U.unop).toIso)
    (fun _ => rfl)

end MathLibrary.SheafTheory
