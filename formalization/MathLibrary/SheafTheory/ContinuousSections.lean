import MathLibrary.SheafTheory.EtaleSpace
import Mathlib.Topology.Sheaves.LocalPredicate

/-! # The sheaf of continuous sections and evaluation of its germs -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace Topology
open TopCat.subpresheafToTypes

universe u v

variable {X : TopCat.{u}} {E : Type v} [TopologicalSpace E]

/-- A continuous section over an open set, recorded as a function into the actual fibers.

Math Workspace anchor: h-b287d0e2914ff881 -/
abbrev ContinuousSection (p : E → X) (U : Opens X) :=
  {s : (x : U) → {e : E // p e = x.1} // Continuous (fun x => (s x).1)}

namespace ContinuousSection

variable {p : E → X} {U : Opens X}

/-- The underlying function of a continuous section.

Math Workspace anchor: h-b287d0e2914ff881 -/
def toFun (s : ContinuousSection p U) : U → E := fun x => (s.1 x).1

/-- The underlying function of a section is continuous.

Math Workspace anchor: h-b287d0e2914ff881 -/
theorem continuous (s : ContinuousSection p U) : Continuous s.toFun := s.2

/-- Projecting a section to the base gives the inclusion of its open domain.

Math Workspace anchor: h-b287d0e2914ff881 -/
theorem projection (s : ContinuousSection p U) : p ∘ s.toFun = Subtype.val :=
  funext fun x => (s.1 x).2

/-- Sections agree if their underlying functions agree pointwise.

Math Workspace anchor: h-b287d0e2914ff881 -/
theorem ext {s t : ContinuousSection p U} (h : ∀ x, s.toFun x = t.toFun x) : s = t :=
  Subtype.ext (funext fun x => Subtype.ext (h x))

/-- A continuous section of a local homeomorphism is an open embedding.

Math Workspace anchor: h-b287d0e2914ff881 -/
theorem isOpenEmbedding (hp : IsLocalHomeomorph p) (s : ContinuousSection p U) :
    IsOpenEmbedding s.toFun :=
  hp.isOpenEmbedding_of_comp (s.projection ▸ U.isOpen.isOpenEmbedding_subtypeVal) s.continuous

/-- Restricting the projection to the range of a section yields a homeomorphism with
the original open set.

Math Workspace anchor: h-b287d0e2914ff881 -/
noncomputable def rangeHomeomorph (hp : IsLocalHomeomorph p) (s : ContinuousSection p U) :
    ↥(Set.range s.toFun) ≃ₜ U :=
  (s.isOpenEmbedding hp).isEmbedding.toHomeomorph.symm

/-- The inverse of the section on its range is the original projection.

Math Workspace anchor: h-b287d0e2914ff881 -/
theorem rangeHomeomorph_apply (hp : IsLocalHomeomorph p) (s : ContinuousSection p U)
    (z : ↥(Set.range s.toFun)) : (s.rangeHomeomorph hp z).1 = p z.1 := by
  rcases z with ⟨_, ⟨x, rfl⟩⟩
  change ((s.isOpenEmbedding hp).isEmbedding.toHomeomorph.symm
    ⟨s.toFun x, Set.mem_range_self x⟩).1 = p (s.toFun x)
  rw [Topology.IsEmbedding.toHomeomorph_symm_apply]
  exact (s.1 x).2.symm

end ContinuousSection

/-- Continuity of the underlying function of a fiber-valued section is a local predicate.

Math Workspace anchor: h-b287d0e2914ff881 -/
def continuousSectionPredicate (p : E → X) :
    TopCat.LocalPredicate (fun x : X => {e : E // p e = x}) where
  pred s := Continuous (fun x => (s x).1)
  res i _ hs := hs.comp (Opens.isOpenEmbedding_of_le i.le).continuous
  locality s h := (TopCat.continuousLocal X E).locality (fun x => (s x).1) h

/-- The sheaf of continuous sections of a map to the base, with restriction of functions.

Math Workspace anchor: h-b287d0e2914ff881 -/
def sectionsSheaf (p : E → X) : X.Sheaf (Type (max u v)) :=
  TopCat.subsheafToTypes (continuousSectionPredicate p)

/-- A continuous map over the base acts on sections by composition.

Math Workspace anchor: h-e67e7df3ea28e874 -/
def sectionsMap {D : Type v} [TopologicalSpace D] {p : E → X} {q : D → X}
    (f : E → D) (hf : Continuous f) (hbase : ∀ e, q (f e) = p e) :
    (sectionsSheaf p).presheaf ⟶ (sectionsSheaf q).presheaf where
  app _ s := ⟨fun x => ⟨f (s.1 x).1, (hbase _).trans (s.1 x).2⟩, hf.comp s.2⟩
  naturality _ _ _ := rfl

section Evaluation

variable {E₀ : Type u} [TopologicalSpace E₀] {p : E₀ → X}

/-- Evaluating a germ of continuous sections of a local homeomorphism gives a bijection
onto the actual fiber.

Math Workspace anchor: h-e67e7df3ea28e874 -/
theorem sectionStalkToFiber_bijective (hp : IsLocalHomeomorph p) (x : X) :
    Function.Bijective (stalkToFiber (continuousSectionPredicate p) x) := by
  constructor
  · apply stalkToFiber_injective (continuousSectionPredicate p) x
    intro U V fU hfU fV hfV heq
    have hval : (fU ⟨x, U.2⟩).1 = (fV ⟨x, V.2⟩).1 := congrArg Subtype.val heq
    obtain ⟨N, hN, hxN, hinj⟩ := hp.isLocallyInjective (fU ⟨x, U.2⟩).1
    let W₀ : Opens X := U.1 ⊓ V.1
    let jU : W₀ ⟶ U.1 := Opens.infLELeft _ _
    let jV : W₀ ⟶ V.1 := Opens.infLERight _ _
    let S : Set W₀ := (fun y => (fU (jU y)).1) ⁻¹' N ∩ (fun y => (fV (jV y)).1) ⁻¹' N
    have hU : Continuous (fun y : U.1 => (fU y).1) := hfU
    have hV : Continuous (fun y : V.1 => (fV y).1) := hfV
    have hS : IsOpen S :=
      (hN.preimage (hU.comp (Opens.isOpenEmbedding_of_le jU.le).continuous)).inter
        (hN.preimage (hV.comp (Opens.isOpenEmbedding_of_le jV.le).continuous))
    let W : Opens X := ⟨Subtype.val '' S, W₀.isOpen.isOpenMap_subtype_val _ hS⟩
    have hxN' := Eq.mp (congrArg (fun e : E₀ => e ∈ N) hval) hxN
    have hxW : x ∈ W := ⟨⟨x, U.2, V.2⟩, ⟨hxN, hxN'⟩, rfl⟩
    let W' : OpenNhds x := ⟨W, hxW⟩
    let iU : W' ⟶ U := homOfLE (by rintro _ ⟨y, _, rfl⟩; exact jU.le y.2)
    let iV : W' ⟶ V := homOfLE (by rintro _ ⟨y, _, rfl⟩; exact jV.le y.2)
    refine ⟨W', iU, iV, fun z => Subtype.ext ?_⟩
    obtain ⟨y, hy, hyz⟩ := z.2
    have hyU : iU z = jU y := Subtype.ext hyz.symm
    have hyV : iV z = jV y := Subtype.ext hyz.symm
    apply hinj
    · exact Eq.mpr (congrArg (fun w : U.1 => (fU w).1 ∈ N) hyU) hy.1
    · exact Eq.mpr (congrArg (fun w : V.1 => (fV w).1 ∈ N) hyV) hy.2
    · exact (fU (iU z)).2.trans (fV (iV z)).2.symm
  · apply stalkToFiber_surjective (continuousSectionPredicate p) x
    intro e
    obtain ⟨c, he, hc⟩ := hp e.1
    let U : Opens X := ⟨c.target, c.open_target⟩
    have hce : c e.1 = x := (congrFun hc e.1).symm.trans e.2
    have hx : x ∈ U := Eq.mp (congrArg (fun y : X => y ∈ c.target) hce) (c.map_source he)
    let s : (y : U) → {d : E₀ // p d = y.1} := fun y =>
      ⟨c.symm y.1, (congrFun hc (c.symm y.1)).trans (c.right_inv y.2)⟩
    refine ⟨⟨U, hx⟩, s, continuousOn_iff_continuous_restrict.mp c.continuousOn_invFun, ?_⟩
    apply Subtype.ext
    exact (congrArg (fun y : X => c.symm y) hce.symm).trans (c.left_inv he)

/-- The evaluation of a germ of continuous sections at its base point.

Math Workspace anchor: h-e67e7df3ea28e874 -/
noncomputable def evaluateSectionGerm (p : E₀ → X) :
    GermSpace (sectionsSheaf p).presheaf → E₀ :=
  fun z => (stalkToFiber (continuousSectionPredicate p) z.point z.germ).1

/-- Germ evaluation preserves the map to the base space.

Math Workspace anchor: h-e67e7df3ea28e874 -/
theorem projection_evaluateSectionGerm (p : E₀ → X) (z : GermSpace (sectionsSheaf p).presheaf) :
    p (evaluateSectionGerm p z) = z.point :=
  (stalkToFiber (continuousSectionPredicate p) z.point z.germ).2

/-- Evaluating a germ represented by an actual section is pointwise evaluation.

Math Workspace anchor: h-e67e7df3ea28e874 -/
theorem evaluateSectionGerm_chartMap (p : E₀ → X) (U : Opens X) (s : ContinuousSection p U)
    (x : U) : evaluateSectionGerm p (GermSpace.chartMap U s x) = s.toFun x :=
  congrArg (fun y : {e : E₀ // p e = x.1} => y.1)
    (stalkToFiber_germ (continuousSectionPredicate p) U x.1 x.2 s)

/-- For a local homeomorphism, the evaluation map on the total germ space is bijective.

Math Workspace anchor: h-e67e7df3ea28e874 -/
theorem evaluateSectionGerm_bijective (hp : IsLocalHomeomorph p) :
    Function.Bijective (evaluateSectionGerm p) := by
  constructor
  · rintro ⟨x, a⟩ ⟨y, b⟩ h
    have hxy : x = y := by
      simpa only [projection_evaluateSectionGerm] using congrArg p h
    subst y
    exact congrArg (GermSpace.mk x) ((sectionStalkToFiber_bijective hp x).1 (Subtype.ext h))
  · intro e
    obtain ⟨a, ha⟩ := (sectionStalkToFiber_bijective hp (p e)).2 ⟨e, rfl⟩
    exact ⟨⟨p e, a⟩, congrArg Subtype.val ha⟩

/-- Evaluation is locally an open section parameterization.

Math Workspace anchor: h-e67e7df3ea28e874 -/
theorem isLocalHomeomorph_evaluateSectionGerm (hp : IsLocalHomeomorph p) :
    IsLocalHomeomorph (evaluateSectionGerm p) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  rintro ⟨x, a⟩
  obtain ⟨U, hx, s, hs⟩ := (sectionsSheaf p).presheaf.germ_exist x a
  have hz : GermSpace.mk x a ∈ GermSpace.chart U s := GermSpace.mk_mem_chart_iff.mpr ⟨hx, hs⟩
  refine ⟨GermSpace.chart U s, (GermSpace.isOpen_chart U s).mem_nhds hz, ?_⟩
  have h := (ContinuousSection.isOpenEmbedding hp (s : ContinuousSection p U)).comp
    (GermSpace.chartHomeomorph U s).isOpenEmbedding
  convert h using 1
  funext z
  rcases z with ⟨_, ⟨y, rfl⟩⟩
  exact evaluateSectionGerm_chartMap p U s y

/-- The evaluation homeomorphism for the sheaf of sections of a local homeomorphism.

Math Workspace anchor: h-e67e7df3ea28e874 -/
noncomputable def sectionGermHomeomorph (hp : IsLocalHomeomorph p) :
    GermSpace (sectionsSheaf p).presheaf ≃ₜ E₀ :=
  (isLocalHomeomorph_evaluateSectionGerm hp).toHomeomorphOfBijective
    (evaluateSectionGerm_bijective hp)

end Evaluation

end MathLibrary.SheafTheory
