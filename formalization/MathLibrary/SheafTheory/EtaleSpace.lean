import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Sheaves.Stalks

/-! # The space of germs of a presheaf of types -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace Topology

universe u

variable {X : TopCat.{u}}

/-- The underlying dependent sum of the stalks of a presheaf of types.

Math Workspace anchor: h-921084ab3fc89506 -/
structure GermSpace (F : X.Presheaf (Type u)) where
  point : X
  germ : F.stalk point

namespace GermSpace

variable {F : X.Presheaf (Type u)}

/-- The underlying space is the dependent sum over the base points.

Math Workspace anchor: h-921084ab3fc89506 -/
def sigmaEquiv (F : X.Presheaf (Type u)) : GermSpace F ≃ (Σ x : X, F.stalk x) where
  toFun z := ⟨z.point, z.germ⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The graph of the germs of one section, parameterized by its open domain.

Math Workspace anchor: h-921084ab3fc89506 -/
noncomputable def chartMap (U : Opens X) (s : F.obj (op U)) : U → GermSpace F :=
  fun x => ⟨x.1, F.germ U x.1 x.2 s⟩

/-- The set traced out by the germs of a section.

Math Workspace anchor: h-921084ab3fc89506 -/
def chart (U : Opens X) (s : F.obj (op U)) : Set (GermSpace F) :=
  Set.range (chartMap U s)

/-- The canonical chart sets, which generate the topology of the germ space.

Math Workspace anchor: h-921084ab3fc89506 -/
def charts (F : X.Presheaf (Type u)) : Set (Set (GermSpace F)) :=
  {S | ∃ (U : Opens X) (s : F.obj (op U)), S = chart U s}

instance instTopologicalSpace (F : X.Presheaf (Type u)) : TopologicalSpace (GermSpace F) :=
  TopologicalSpace.generateFrom (charts F)

/-- A germ belongs to a chart exactly when it is the chart's germ over its base point.

Math Workspace anchor: h-921084ab3fc89506 -/
theorem mk_mem_chart_iff {U : Opens X} {s : F.obj (op U)} {x : X} {a : F.stalk x} :
    GermSpace.mk x a ∈ chart U s ↔ ∃ hx : x ∈ U, F.germ U x hx s = a := by
  constructor
  · rintro ⟨⟨y, hy⟩, h⟩
    change GermSpace.mk y (F.germ U y hy s) = GermSpace.mk x a at h
    cases h
    exact ⟨hy, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- Restricting a section gives a subchart of the original chart.

Math Workspace anchor: h-921084ab3fc89506 -/
theorem chart_restrict_subset {U V : Opens X} (i : V ⟶ U) (s : F.obj (op U)) :
    chart V (F.map i.op s) ⊆ chart U s := by
  rintro _ ⟨x, rfl⟩
  exact mk_mem_chart_iff.mpr ⟨i.le x.2, (F.germ_res_apply i x.1 x.2 s).symm⟩

/-- The ranges of the section charts form a basis, including for the empty space.

Math Workspace anchor: h-921084ab3fc89506 -/
theorem isTopologicalBasis_charts (F : X.Presheaf (Type u)) :
    IsTopologicalBasis (charts F) := by
  refine ⟨?_, Set.sUnion_eq_univ_iff.mpr ?_, rfl⟩
  · rintro _ ⟨U, s, rfl⟩ _ ⟨V, t, rfl⟩ ⟨x, a⟩ ⟨hs, ht⟩
    obtain ⟨hxU, hs⟩ := mk_mem_chart_iff.mp hs
    obtain ⟨hxV, ht⟩ := mk_mem_chart_iff.mp ht
    obtain ⟨W, hxW, i, j, heq⟩ := F.germ_eq x hxU hxV s t (hs.trans ht.symm)
    refine ⟨chart W (F.map i.op s), ⟨W, _, rfl⟩, ?_, ?_⟩
    · exact mk_mem_chart_iff.mpr ⟨hxW, (F.germ_res_apply i x hxW s).trans hs⟩
    · refine Set.subset_inter (chart_restrict_subset i s) ?_
      have h : (F.map i.op) s = (F.map j.op) t := heq
      rw [h]
      exact chart_restrict_subset j t
  · rintro ⟨x, a⟩
    obtain ⟨U, hx, s, hs⟩ := F.germ_exist x a
    exact ⟨chart U s, ⟨U, s, rfl⟩, mk_mem_chart_iff.mpr ⟨hx, hs⟩⟩

/-- Each chart set is open in the germ space.

Math Workspace anchor: h-921084ab3fc89506 -/
theorem isOpen_chart (U : Opens X) (s : F.obj (op U)) :
    IsOpen (chart U s) :=
  (isTopologicalBasis_charts F).isOpen ⟨U, s, rfl⟩

/-- Taking the germ of a fixed section is continuous as a map from its open domain.

Math Workspace anchor: h-0814be51bda84fbd -/
theorem continuous_chartMap (U : Opens X) (s : F.obj (op U)) :
    Continuous (chartMap U s) := by
  apply (isTopologicalBasis_charts F).continuous_iff.mpr
  rintro _ ⟨V, t, rfl⟩
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨hxV, heq⟩ := mk_mem_chart_iff.mp hx
  obtain ⟨W, hxW, i, j, hW⟩ := F.germ_eq x.1 x.2 hxV s t heq.symm
  refine ⟨Subtype.val ⁻¹' (W : Set X), ?_, W.isOpen.preimage continuous_subtype_val, hxW⟩
  intro y hy
  exact mk_mem_chart_iff.mpr ⟨j.le hy, (F.germ_ext W hy i j hW).symm⟩

/-- The germ-space projection is continuous.

Math Workspace anchor: h-0814be51bda84fbd -/
theorem continuous_point (F : X.Presheaf (Type u)) :
    Continuous (GermSpace.point : GermSpace F → X) := by
  apply continuous_def.mpr
  intro S hS
  apply (isTopologicalBasis_charts F).isOpen_iff.mpr
  rintro ⟨x, a⟩ hxS
  obtain ⟨U, hxU, s, hs⟩ := F.germ_exist x a
  let V : Opens X := ⟨S, hS⟩
  let i : U ⊓ V ⟶ U := Opens.infLELeft U V
  refine ⟨chart (U ⊓ V) (F.map i.op s), ⟨U ⊓ V, _, rfl⟩, ?_, ?_⟩
  · exact mk_mem_chart_iff.mpr ⟨⟨hxU, hxS⟩, (F.germ_res_apply i x ⟨hxU, hxS⟩ s).trans hs⟩
  · rintro _ ⟨y, rfl⟩
    exact y.2.2

private theorem point_mem_of_mem_chart {U : Opens X} {s : F.obj (op U)} {z : GermSpace F}
    (hz : z ∈ chart U s) : z.point ∈ U := by
  rcases hz with ⟨y, rfl⟩
  exact y.2

/-- The restriction of the projection to a chart is a homeomorphism to its original
open domain, with inverse given by the germ of the section.

Math Workspace anchor: h-0814be51bda84fbd -/
noncomputable def chartHomeomorph (U : Opens X) (s : F.obj (op U)) :
    ↥(chart U s) ≃ₜ ↥U where
  toFun z := ⟨z.1.point, point_mem_of_mem_chart z.2⟩
  invFun x := ⟨chartMap U s x, Set.mem_range_self x⟩
  left_inv := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_point F).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_chartMap U s).subtype_mk _

/-- The chart homeomorphism sends each germ to its base point.

Math Workspace anchor: h-0814be51bda84fbd -/
theorem chartHomeomorph_apply (U : Opens X) (s : F.obj (op U)) (z : ↥(chart U s)) :
    (chartHomeomorph U s z).1 = z.1.point := rfl

/-- The projection from the germ space to its base is a local homeomorphism.

Math Workspace anchor: h-0814be51bda84fbd -/
theorem isLocalHomeomorph_point (F : X.Presheaf (Type u)) :
    IsLocalHomeomorph (GermSpace.point : GermSpace F → X) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  rintro ⟨x, a⟩
  obtain ⟨U, hx, s, hs⟩ := F.germ_exist x a
  refine ⟨chart U s, (isOpen_chart U s).mem_nhds (mk_mem_chart_iff.mpr ⟨hx, hs⟩), ?_⟩
  exact U.isOpen.isOpenEmbedding_subtypeVal.comp (chartHomeomorph U s).isOpenEmbedding

/-- A map from the germ space is continuous if it is continuous along every chart map.

Math Workspace anchor: h-0814be51bda84fbd -/
theorem continuous_of_chartMap {Y : Type*} [TopologicalSpace Y] {g : GermSpace F → Y}
    (h : ∀ (U : Opens X) (s : F.obj (op U)), Continuous (g ∘ chartMap U s)) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, a⟩
  obtain ⟨U, hx, s, hs⟩ := F.germ_exist x a
  let z : ↥(chart U s) := ⟨⟨x, a⟩, mk_mem_chart_iff.mpr ⟨hx, hs⟩⟩
  have hg : Continuous (g ∘ (Subtype.val : ↥(chart U s) → GermSpace F)) := by
    convert (h U s).comp (chartHomeomorph U s).continuous using 1
    funext w
    rcases w with ⟨_, ⟨y, rfl⟩⟩
    rfl
  exact (isOpen_chart U s).isOpenEmbedding_subtypeVal.continuousAt_iff.mp
    (show ContinuousAt (g ∘ Subtype.val) z from hg.continuousAt)

end GermSpace

end MathLibrary.SheafTheory
