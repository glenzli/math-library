import MathLibrary.Topology.PerfectImageBasis
import Mathlib.Topology.NhdsSet
import Mathlib.Order.Filter.CountablyGenerated

open Set Topology TopologicalSpace Filter Function

namespace MathLibrary.Topology.FiberOpenNeighborhoodBases

open PerfectImageBasis

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- A family of open neighborhoods containing the whole set K, cofinal among
all open neighborhoods of K. It is not a family of pointwise local bases. -/
def IsOpenOuterBasis {ι : Sort*} (K : Set E) (U : ι → Set E) : Prop :=
  (∀ i, IsOpen (U i) ∧ K ⊆ U i) ∧
    ∀ O : Set E, IsOpen O → K ⊆ O → ∃ i, U i ⊆ O

/-- A true outer open basis is a filter basis for the neighborhood filter
of the whole set. -/
theorem IsOpenOuterBasis.hasBasis {ι : Type*} {K : Set E} {U : ι → Set E}
    (h : IsOpenOuterBasis K U) :
    (𝓝ˢ K).HasBasis (fun _ : ι => True) U := by
  constructor
  intro S
  constructor
  · intro hS
    obtain ⟨O,hO,hKO,hOS⟩ := mem_nhdsSet_iff_exists.mp hS
    obtain ⟨i,hi⟩ := h.2 O hO hKO
    exact ⟨i,trivial,hi.trans hOS⟩
  · rintro ⟨i,_,hi⟩
    exact mem_nhdsSet_iff_exists.mpr ⟨U i,(h.1 i).1,(h.1 i).2,hi⟩

/-- The actual existence of a natural-number indexed open outer basis is
equivalent to countable generation of the neighborhood filter of K. -/
theorem countablyGenerated_nhdsSet_iff (K : Set E) :
    (𝓝ˢ K).IsCountablyGenerated ↔ ∃ U : ℕ → Set E, IsOpenOuterBasis K U := by
  constructor
  · intro h
    letI := h
    obtain ⟨U,hU,hb⟩ := (hasBasis_nhdsSet K).exists_antitone_subbasis
    refine ⟨U,hU,?_⟩
    intro O hO hKO
    obtain ⟨i,_,hi⟩ := hb.1.mem_iff.mp (mem_nhdsSet_iff_exists.mpr ⟨O,hO,hKO,Subset.rfl⟩)
    exact ⟨i,hi⟩
  · rintro ⟨U,hU⟩
    exact hU.hasBasis.isCountablyGenerated

/-- Math Workspace anchor: h-3250dbc118c99ee2
Pull back each member of a given point open neighborhood basis to obtain
a basis of the whole fiber, preserving the exact index type. No compactness
hypothesis is required. -/
theorem preimage_outerBasis {ι : Sort*} (f : E → B) (hc : Continuous f)
    (hcl : IsClosedMap f) (b : B) {V : ι → Set B}
    (hV : IsOpenOuterBasis {b} V) :
    IsOpenOuterBasis (f ⁻¹' {b}) (fun i => f ⁻¹' V i) := by
  refine ⟨fun i => ⟨(hV.1 i).1.preimage hc,preimage_mono (hV.1 i).2⟩,?_⟩
  intro O hO hKO
  have hb : b ∈ saturatedCore f O := (mem_saturatedCore_iff f O b).mpr hKO
  have hsub : {b} ⊆ saturatedCore f O := singleton_subset_iff.mpr hb
  obtain ⟨i,hi⟩ := hV.2 _ (saturatedCore_isOpen f hcl hO) hsub
  exact ⟨i,(preimage_mono hi).trans (preimage_saturatedCore_subset f O)⟩

/-- Math Workspace anchor: h-3250dbc118c99ee2
Apply the precise saturated core W(U) to each given open outer basis member
of the whole fiber to obtain a point neighborhood basis with the same index
type. Only closedness, continuity and surjectivity are used. -/
theorem saturatedCore_outerBasis {ι : Sort*} (f : E → B) (hc : Continuous f)
    (hcl : IsClosedMap f) (hs : Surjective f) (b : B) {U : ι → Set E}
    (hU : IsOpenOuterBasis (f ⁻¹' {b}) U) :
    IsOpenOuterBasis {b} (fun i => saturatedCore f (U i)) := by
  refine ⟨fun i => ⟨saturatedCore_isOpen f hcl (hU.1 i).1,
    singleton_subset_iff.mpr ((mem_saturatedCore_iff f _ _).mpr (hU.1 i).2)⟩,?_⟩
  intro O hO hbO
  obtain ⟨i,hi⟩ := hU.2 (f ⁻¹' O) (hO.preimage hc) (preimage_mono hbO)
  refine ⟨i,?_⟩
  intro c hci
  obtain ⟨x,hx⟩ := hs c
  have hxU := (mem_saturatedCore_iff f (U i) c).mp hci (show x ∈ f ⁻¹' {c} from hx)
  simpa only [mem_preimage,hx] using hi hxU

/-- Math Workspace anchor: h-3250dbc118c99ee2
The existence of open bases indexed by any one fixed index type is the same
for the point and for the entire fiber. In particular this applies at every
cardinality, not merely at countable cardinality. -/
theorem exists_outerBasis_iff {ι : Sort*} (f : E → B) (hc : Continuous f)
    (hcl : IsClosedMap f) (hs : Surjective f) (b : B) :
    (∃ V : ι → Set B, IsOpenOuterBasis {b} V) ↔
      (∃ U : ι → Set E, IsOpenOuterBasis (f ⁻¹' {b}) U) := by
  constructor
  · rintro ⟨V,hV⟩
    exact ⟨_,preimage_outerBasis f hc hcl b hV⟩
  · rintro ⟨U,hU⟩
    exact ⟨_,saturatedCore_outerBasis f hc hcl hs b hU⟩

/-- Math Workspace anchor: h-3250dbc118c99ee2
The precise fiber criterion: a target point has a countable local
neighborhood basis iff the entire fiber has a countable open outer basis.
Compactness of the fibers is not assumed. -/
theorem countable_point_iff_fiber_outerBasis (f : E → B) (hc : Continuous f)
    (hcl : IsClosedMap f) (hs : Surjective f) (b : B) :
    (𝓝 b).IsCountablyGenerated ↔
      ∃ U : ℕ → Set E, IsOpenOuterBasis (f ⁻¹' {b}) U := by
  rw [← nhdsSet_singleton]
  exact (countablyGenerated_nhdsSet_iff {b}).trans (exists_outerBasis_iff f hc hcl hs b)

/-- The same equivalence in standard Mathlib filter terms; the continuous
closed-map identity comap_nhds_eq is reused directly. -/
theorem countable_point_iff_fiber_filter (f : E → B) (hc : Continuous f)
    (hcl : IsClosedMap f) (hs : Surjective f) (b : B) :
    (𝓝 b).IsCountablyGenerated ↔ (𝓝ˢ (f ⁻¹' {b})).IsCountablyGenerated := by
  rw [← hcl.comap_nhds_eq hc]
  constructor
  · intro h
    letI := h
    infer_instance
  · intro h
    letI := h
    rw [← map_comap_of_surjective hs (𝓝 b)]
    infer_instance

end MathLibrary.Topology.FiberOpenNeighborhoodBases
