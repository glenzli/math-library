import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Maps.Proper.Basic

open Set Topology TopologicalSpace Metric Function

namespace MathLibrary.Topology.FiberHausdorffMetric

variable {E B : Type*} [MetricSpace E] [TopologicalSpace B]

/-- The actual nonempty compact fiber of a surjective perfect map.
Mathlib's proper maps are precisely continuous closed maps with compact fibers. -/
def fiber (f : E → B) (hp : IsProperMap f) (hs : Surjective f) (b : B) :
    NonemptyCompacts E :=
  ⟨⟨f ⁻¹' {b}, hp.isCompact_preimage isCompact_singleton⟩,
    by obtain ⟨x,hx⟩ := hs b; exact ⟨x,hx⟩⟩

@[simp] theorem coe_fiber (f : E → B) (hp : IsProperMap f) (hs : Surjective f) (b : B) :
    (fiber f hp hs b : Set E) = f ⁻¹' {b} := rfl

private theorem fiber_injective (f : E → B) (hp : IsProperMap f) (hs : Surjective f) :
    Injective (fiber f hp hs) := by
  intro b c h
  obtain ⟨x,hx⟩ := hs b
  have hb : x ∈ fiber f hp hs b := hx
  rw [h] at hb
  exact hx.symm.trans hb

private theorem upper_preimage (f : E → B) (hp : IsProperMap f) (hs : Surjective f)
    (U : Set E) :
    (fiber f hp hs) ⁻¹' {K : NonemptyCompacts E | (K : Set E) ⊆ U} = (f '' Uᶜ)ᶜ := by
  ext b
  simp only [mem_preimage, mem_setOf_eq, coe_fiber, mem_compl_iff, mem_image]
  constructor
  · intro h ⟨x,hx,hfx⟩
    exact hx (h hfx)
  · intro h x hx
    by_contra hxu
    exact h ⟨x,hxu,hx⟩

private theorem lower_preimage (f : E → B) (hp : IsProperMap f) (hs : Surjective f)
    (U : Set E) :
    (fiber f hp hs) ⁻¹' {K : NonemptyCompacts E | ((K : Set E) ∩ U).Nonempty} = f '' U := by
  ext b
  simp only [mem_preimage, mem_setOf_eq, coe_fiber, nonempty_def, mem_inter_iff,
    mem_singleton_iff, mem_image]
  constructor
  · rintro ⟨x,hfx,hxU⟩
    exact ⟨x,hxU,hfx⟩
  · rintro ⟨x,hxU,hfx⟩
    exact ⟨x,hfx,hxU⟩

private theorem fiber_continuous (f : E → B) (hp : IsProperMap f) (hs : Surjective f)
    (ho : IsOpenMap f) : Continuous (fiber f hp hs) := by
  apply NonemptyCompacts.isTopologicalBasis.continuous_iff.mpr
  rintro _ ⟨u,⟨hfin,_,hu⟩,rfl⟩
  have hu' : IsOpen (⋃₀ u) := isOpen_sUnion hu
  have hupper : IsOpen ((fiber f hp hs) ⁻¹'
      {K : NonemptyCompacts E | (K : Set E) ⊆ ⋃₀ u}) := by
    rw [upper_preimage]
    exact (hp.isClosedMap _ hu'.isClosed_compl).isOpen_compl
  have hlower (U : Set E) (hU : U ∈ u) : IsOpen ((fiber f hp hs) ⁻¹'
      {K : NonemptyCompacts E | ((K : Set E) ∩ U).Nonempty}) := by
    rw [lower_preimage]
    exact ho U (hu U hU)
  have he : (fiber f hp hs) ⁻¹'
        {K : NonemptyCompacts E | (K : Set E) ⊆ ⋃₀ u ∧
          ∀ U ∈ u, ((K : Set E) ∩ U).Nonempty} =
      ((fiber f hp hs) ⁻¹' {K : NonemptyCompacts E | (K : Set E) ⊆ ⋃₀ u}) ∩
        ⋂ U ∈ u, (fiber f hp hs) ⁻¹'
          {K : NonemptyCompacts E | ((K : Set E) ∩ U).Nonempty} := by
    ext b
    simp
  rw [he]
  exact hupper.inter (hfin.isOpen_biInter hlower)

/-- Math Workspace anchor: h-fd3764e2d8aac795
The true fiber map is a topological embedding into the actual Hausdorff metric
hyperspace of nonempty compact subsets. -/
theorem fiber_embedding (f : E → B) (hp : IsProperMap f) (hs : Surjective f)
    (ho : IsOpenMap f) : IsEmbedding (fiber f hp hs) := by
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun W => ?_⟩, fiber_injective f hp hs⟩
  change IsOpen W ↔ @IsOpen B (TopologicalSpace.induced (fiber f hp hs) inferInstance) W
  rw [isOpen_induced_iff]
  constructor
  · intro hW
    refine ⟨{K : NonemptyCompacts E | (K : Set E) ⊆ f ⁻¹' W},
      NonemptyCompacts.isOpen_subsets_of_isOpen (hW.preimage hp.continuous), ?_⟩
    ext b
    simp only [mem_preimage,mem_setOf_eq,coe_fiber,subset_def, mem_singleton_iff]
    constructor
    · intro hb
      obtain ⟨x,hx⟩ := hs b
      simpa only [hx] using hb x hx
    · intro hb x hx
      simpa only [hx] using hb
  · rintro ⟨V,hV,rfl⟩
    exact hV.preimage (fiber_continuous f hp hs ho)

/-- Math Workspace anchor: h-fd3764e2d8aac795
Pull back the actual Hausdorff metric on nonempty compact sets along the fiber
embedding, preserving the pre-existing topology of the base by construction. -/
@[reducible] noncomputable def fiberMetric (f : E → B) (hp : IsProperMap f) (hs : Surjective f)
    (ho : IsOpenMap f) : MetricSpace B :=
  (fiber_embedding f hp hs ho).comapMetricSpace (fiber f hp hs)

/-- Math Workspace anchor: h-fd3764e2d8aac795
The distance is exactly the source's Hausdorff distance between fibers. -/
theorem fiberMetric_dist (f : E → B) (hp : IsProperMap f) (hs : Surjective f)
    (ho : IsOpenMap f) (b c : B) :
    @dist B (fiberMetric f hp hs ho).toDist b c =
      hausdorffDist (f ⁻¹' {b}) (f ⁻¹' {c}) := by
  change dist (fiber f hp hs b) (fiber f hp hs c) = _
  rw [NonemptyCompacts.dist_eq, coe_fiber, coe_fiber]

/-- Math Workspace anchor: h-fd3764e2d8aac795
The literal two directed suprema formula in the textbook agrees with the
constructed metric. Both sets of infimal distances are nonempty and bounded. -/
theorem fiberMetric_sup_formula (f : E → B) (hp : IsProperMap f) (hs : Surjective f)
    (ho : IsOpenMap f) (b c : B) :
    @dist B (fiberMetric f hp hs ho).toDist b c =
      max (sSup ((fun x => infDist x (f ⁻¹' {c})) '' (f ⁻¹' {b})))
        (sSup ((fun y => infDist y (f ⁻¹' {b})) '' (f ⁻¹' {c}))) := by
  rw [fiberMetric_dist]
  let A : Set E := f ⁻¹' {b}
  let C : Set E := f ⁻¹' {c}
  have hA : A.Nonempty := (fiber f hp hs b).nonempty
  have hC : C.Nonempty := (fiber f hp hs c).nonempty
  have hf : hausdorffEDist A C ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hA hC
      (hp.isCompact_preimage isCompact_singleton : IsCompact A).isBounded
      (hp.isCompact_preimage isCompact_singleton : IsCompact C).isBounded
  have hf' : hausdorffEDist C A ≠ ⊤ := by rwa [hausdorffEDist_comm]
  have h1 (x : E) (hx : x ∈ A) : infDist x C ≤ hausdorffDist A C :=
    infDist_le_hausdorffDist_of_mem hx hf
  have h2 (y : E) (hy : y ∈ C) : infDist y A ≤ hausdorffDist A C := by
    rw [hausdorffDist_comm]
    exact infDist_le_hausdorffDist_of_mem hy hf'
  have hb1 : BddAbove ((fun x => infDist x C) '' A) :=
    ⟨hausdorffDist A C, by rintro _ ⟨x,hx,rfl⟩; exact h1 x hx⟩
  have hb2 : BddAbove ((fun y => infDist y A) '' C) :=
    ⟨hausdorffDist A C, by rintro _ ⟨y,hy,rfl⟩; exact h2 y hy⟩
  change hausdorffDist A C =
    max (sSup ((fun x => infDist x C) '' A)) (sSup ((fun y => infDist y A) '' C))
  apply le_antisymm
  · apply hausdorffDist_le_of_infDist
    · obtain ⟨x,hx⟩ := hA
      exact infDist_nonneg.trans ((le_csSup hb1 (mem_image_of_mem _ hx)).trans (le_max_left _ _))
    · intro x hx
      exact (le_csSup hb1 (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · intro y hy
      exact (le_csSup hb2 (mem_image_of_mem _ hy)).trans (le_max_right _ _)
  · apply max_le
    · exact csSup_le (hA.image _) (by rintro _ ⟨x,hx,rfl⟩; exact h1 x hx)
    · exact csSup_le (hC.image _) (by rintro _ ⟨y,hy,rfl⟩; exact h2 y hy)

/-- Math Workspace anchor: h-fd3764e2d8aac795
The induced metric's topology is identically the original base topology. -/
theorem fiberMetric_topology (f : E → B) (hp : IsProperMap f) (hs : Surjective f)
    (ho : IsOpenMap f) :
    (fiberMetric f hp hs ho).toUniformSpace.toTopologicalSpace = (‹TopologicalSpace B›) := rfl

/-- Math Workspace anchor: h-fd3764e2d8aac795
An open, continuous, closed surjection with compact fibers onto any
topological space admits the exact compatible fiber Hausdorff metric. -/
theorem exists_compatible_fiberMetric (f : E → B) (hc : Continuous f)
    (hcl : IsClosedMap f) (hs : Surjective f) (ho : IsOpenMap f)
    (hK : ∀ b : B, IsCompact (f ⁻¹' {b})) :
    ∃ m : MetricSpace B, m.toUniformSpace.toTopologicalSpace = (‹TopologicalSpace B›) ∧
      ∀ b c, @dist B m.toDist b c = hausdorffDist (f ⁻¹' {b}) (f ⁻¹' {c}) := by
  have hp := isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hc,hcl,hK⟩
  exact ⟨fiberMetric f hp hs ho, fiberMetric_topology f hp hs ho,
    fiberMetric_dist f hp hs ho⟩

end MathLibrary.Topology.FiberHausdorffMetric
