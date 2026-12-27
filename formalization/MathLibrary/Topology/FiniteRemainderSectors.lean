import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.DenseEmbedding

/-!
# The finite exterior partition compactification
-/

open Set Filter Topology TopologicalSpace Function

namespace MathLibrary.Topology.FiniteRemainderSectors

variable {X I : Type*} [TopologicalSpace X]

/-- The three mathematical conditions on the open exterior sectors. -/
structure IsExteriorPartition (U : I → Set X) : Prop where
  isOpen : ∀ i, IsOpen (U i)
  pairwise : Pairwise (fun i j => Disjoint (U i) (U j))
  compact_core : IsCompact ((⋃ i, U i)ᶜ)
  escapes : ∀ i (K : Set X), IsCompact K → ¬ U i ⊆ K

/-- The actual disjoint sum of the original points and the new labeled points.
Its topology is specified below, not the coproduct topology. -/
def SectorSpace (_U : I → Set X) := X ⊕ I

def old (U : I → Set X) (x : X) : SectorSpace U := Sum.inl x

def endpoint (U : I → Set X) (i : I) : SectorSpace U := Sum.inr i

omit [TopologicalSpace X] in
theorem old_injective (U : I → Set X) : Injective (old U) := fun _ _ h => Sum.inl.inj h

omit [TopologicalSpace X] in
theorem endpoint_injective (U : I → Set X) : Injective (endpoint U) :=
  fun _ _ h => Sum.inr.inj h

omit [TopologicalSpace X] in
@[simp] theorem old_ne_endpoint (U : I → Set X) (x : X) (i : I) :
    old U x ≠ endpoint U i := Sum.inl_ne_inr

omit [TopologicalSpace X] in
@[simp] theorem endpoint_ne_old (U : I → Set X) (i : I) (x : X) :
    endpoint U i ≠ old U x := Sum.inr_ne_inl

omit [TopologicalSpace X] in
theorem old_or_endpoint {U : I → Set X} (z : SectorSpace U) :
    (∃ x, old U x = z) ∨ (∃ i, endpoint U i = z) := by
  change X ⊕ I at z
  cases z with
  | inl x => exact Or.inl ⟨x,rfl⟩
  | inr i => exact Or.inr ⟨i,rfl⟩

/-- The topology is precisely the original open inverse image condition
and the escape-neighborhood condition at each new point. -/
instance sectorTopology (U : I → Set X) : TopologicalSpace (SectorSpace U) where
  IsOpen O := IsOpen (old U ⁻¹' O) ∧
    ∀ i, endpoint U i ∈ O → ∃ K : Set X, IsCompact K ∧ old U '' (U i \ K) ⊆ O
  isOpen_univ := ⟨by simp, fun i _ => ⟨∅, isCompact_empty, subset_univ _⟩⟩
  isOpen_inter O P ho hp := by
    refine ⟨ho.1.inter hp.1, ?_⟩
    intro i hi
    obtain ⟨K,hK,hKO⟩ := ho.2 i hi.1
    obtain ⟨L,hL,hLP⟩ := hp.2 i hi.2
    refine ⟨K ∪ L,hK.union hL,?_⟩
    rintro z ⟨x,hx,rfl⟩
    exact ⟨hKO ⟨x,⟨hx.1,fun h => hx.2 (Or.inl h)⟩,rfl⟩,
      hLP ⟨x,⟨hx.1,fun h => hx.2 (Or.inr h)⟩,rfl⟩⟩
  isOpen_sUnion S h := by
    refine ⟨?_,?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun O hO => (h O hO).1
    · rintro i ⟨O,hOS,hiO⟩
      obtain ⟨K,hK,hsub⟩ := (h O hOS).2 i hiO
      exact ⟨K,hK,hsub.trans (subset_sUnion_of_mem hOS)⟩

theorem open_iff {U : I → Set X} (O : Set (SectorSpace U)) :
    IsOpen O ↔ IsOpen (old U ⁻¹' O) ∧
      ∀ i, endpoint U i ∈ O → ∃ K : Set X, IsCompact K ∧ old U '' (U i \ K) ⊆ O :=
  Iff.rfl

/-- The actual textbook basic neighborhood N_i(K). -/
def basic (U : I → Set X) (i : I) (K : Set X) : Set (SectorSpace U) :=
  {endpoint U i} ∪ old U '' (U i \ K)

omit [TopologicalSpace X] in
@[simp] theorem endpoint_mem_basic {U : I → Set X} (i : I) (K : Set X) :
    endpoint U i ∈ basic U i K := Or.inl rfl

omit [TopologicalSpace X] in
@[simp] theorem old_mem_basic {U : I → Set X} {i : I} {K : Set X} {x : X} :
    old U x ∈ basic U i K ↔ x ∈ U i \ K := by
  constructor
  · rintro (h | ⟨y,hy,he⟩)
    · exact (old_ne_endpoint U x i h).elim
    · rwa [(old_injective U he).symm]
  · intro hx
    exact Or.inr ⟨x,hx,rfl⟩

omit [TopologicalSpace X] in
@[simp] theorem endpoint_mem_basic_iff {U : I → Set X} {i j : I} {K : Set X} :
    endpoint U j ∈ basic U i K ↔ j = i := by
  constructor
  · rintro (h | ⟨x,_,hx⟩)
    · exact endpoint_injective U h
    · exact (old_ne_endpoint U x j hx).elim
  · intro he
    subst j
    exact endpoint_mem_basic i K

/-- Math Workspace anchor: h-a07ea3966139337e
The actual inclusion of the original space is an open embedding. -/
theorem old_isOpenEmbedding (U : I → Set X) : IsOpenEmbedding (old U) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_def.mpr fun O hO => ((open_iff O).mp hO).1) (old_injective U) ?_
  intro V hV
  refine (open_iff _).mpr ⟨?_,?_⟩
  · rwa [preimage_image_eq _ (old_injective U)]
  · rintro i ⟨x,_,he⟩
    exact (old_ne_endpoint U x i he).elim

/-- Math Workspace anchor: h-a07ea3966139337e
The specified basic neighborhoods are open and form the actual neighborhood
basis at each new point in the constructed topology. -/
theorem basic_isOpen [T2Space X] {U : I → Set X}
    (hU : ∀ i, IsOpen (U i)) (i : I) {K : Set X} (hK : IsCompact K) :
    IsOpen (basic U i K) := by
  refine (open_iff _).mpr ⟨?_,?_⟩
  · have he : old U ⁻¹' basic U i K = U i \ K := Set.ext fun _ => old_mem_basic
    rw [he]
    exact (hU i).sdiff hK.isClosed
  · intro j hj
    have hi : j = i := endpoint_mem_basic_iff.mp hj
    subst j
    exact ⟨K,hK,subset_union_right⟩

/-- Math Workspace anchor: h-a07ea3966139337e -/
theorem endpoint_hasBasis [T2Space X] {U : I → Set X}
    (hU : ∀ i, IsOpen (U i)) (i : I) :
    (𝓝 (endpoint U i)).HasBasis (fun K : Set X => IsCompact K) (basic U i) := by
  refine ⟨fun O => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨V,hVO,hVo,hiV⟩ := mem_nhds_iff.mp h
    obtain ⟨K,hK,hKV⟩ := ((open_iff V).mp hVo).2 i hiV
    refine ⟨K,hK,?_⟩
    exact (union_subset (singleton_subset_iff.mpr hiV) hKV).trans hVO
  · rintro ⟨K,hK,hKO⟩
    exact mem_of_superset ((basic_isOpen hU i hK).mem_nhds (endpoint_mem_basic i K)) hKO

omit [TopologicalSpace X] in
private theorem old_image_disjoint {U : I → Set X} {A B : Set X} (h : Disjoint A B) :
    Disjoint (old U '' A) (old U '' B) := by
  rw [Set.disjoint_left] at *
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact h hx ((old_injective U he) ▸ hy)

private theorem mixed_separation [T2Space X] [LocallyCompactSpace X]
    {U : I → Set X} (hU : IsExteriorPartition U) (x : X) (i : I) :
    ∃ A B : Set (SectorSpace U), IsOpen A ∧ IsOpen B ∧
      old U x ∈ A ∧ endpoint U i ∈ B ∧ Disjoint A B := by
  obtain ⟨K,hK,hxK,_⟩ := exists_compact_subset (x := x) isOpen_univ (mem_univ x)
  refine ⟨old U '' interior K,basic U i K, (old_isOpenEmbedding U).isOpenMap _ isOpen_interior,
    basic_isOpen hU.isOpen i hK,⟨x,hxK,rfl⟩,endpoint_mem_basic i K,?_⟩
  rw [Set.disjoint_left]
  rintro z ⟨y,hy,rfl⟩ hz
  exact (old_mem_basic.mp hz).2 (interior_subset hy)

private theorem sector_t2 [T2Space X] [LocallyCompactSpace X]
    {U : I → Set X} (hU : IsExteriorPartition U) : T2Space (SectorSpace U) := by
  constructor
  intro a b hab
  rcases old_or_endpoint a with ⟨x,rfl⟩ | ⟨i,rfl⟩
  · rcases old_or_endpoint b with ⟨y,rfl⟩ | ⟨j,rfl⟩
    · have hxy : x ≠ y := fun he => hab (congrArg (old U) he)
      obtain ⟨A,B,hA,hB,hx,hy,hd⟩ := t2_separation hxy
      exact ⟨old U '' A,old U '' B,(old_isOpenEmbedding U).isOpenMap _ hA,
        (old_isOpenEmbedding U).isOpenMap _ hB,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,old_image_disjoint hd⟩
    · exact mixed_separation hU x j
  · rcases old_or_endpoint b with ⟨x,rfl⟩ | ⟨j,rfl⟩
    · obtain ⟨A,B,hA,hB,hx,hi,hd⟩ := mixed_separation hU x i
      exact ⟨B,A,hB,hA,hi,hx,hd.symm⟩
    · have hij : i ≠ j := fun he => hab (congrArg (endpoint U) he)
      refine ⟨basic U i ∅,basic U j ∅,basic_isOpen hU.isOpen i isCompact_empty,
        basic_isOpen hU.isOpen j isCompact_empty,endpoint_mem_basic i _,endpoint_mem_basic j _,?_⟩
      rw [Set.disjoint_left]
      intro z hzi hzj
      rcases old_or_endpoint z with ⟨x,rfl⟩ | ⟨k,rfl⟩
      · exact (Set.disjoint_left.mp (hU.pairwise hij)) (old_mem_basic.mp hzi).1
          (old_mem_basic.mp hzj).1
      · exact hij ((endpoint_mem_basic_iff.mp hzi).symm.trans (endpoint_mem_basic_iff.mp hzj))

private theorem sector_compact [Finite I] {U : I → Set X}
    (hU : IsExteriorPartition U) : CompactSpace (SectorSpace U) := by
  classical
  refine ⟨isCompact_iff_finite_subcover.mpr ?_⟩
  intro A V hV hc
  have hcover (i : I) : ∃ a, endpoint U i ∈ V a := mem_iUnion.mp (hc (mem_univ _))
  choose a ha using hcover
  have hchoose (i : I) : ∃ K : Set X, IsCompact K ∧ old U '' (U i \ K) ⊆ V (a i) :=
    ((open_iff _).mp (hV (a i))).2 i (ha i)
  choose K hK hsub using hchoose
  let C : Set X := ((⋃ i, U i)ᶜ) ∪ ⋃ i, K i
  have hC : IsCompact C := hU.compact_core.union (isCompact_iUnion hK)
  have hCo : IsCompact (old U '' C) := hC.image (old_isOpenEmbedding U).continuous
  obtain ⟨t,ht⟩ := hCo.elim_finite_subcover V hV ((subset_univ _).trans hc)
  letI := Fintype.ofFinite I
  refine ⟨t ∪ Finset.univ.image a,?_⟩
  intro z _
  rcases old_or_endpoint z with ⟨x,rfl⟩ | ⟨i,rfl⟩
  · by_cases hx : x ∈ C
    · obtain ⟨v,hv⟩ := mem_iUnion.mp (ht ⟨x,hx,rfl⟩)
      obtain ⟨hvt,hxv⟩ := mem_iUnion.mp hv
      exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨Finset.mem_union_left _ hvt,hxv⟩⟩
    · have hxU : x ∈ ⋃ i, U i := by
        by_contra hh
        exact hx (Or.inl hh)
      obtain ⟨i,hxi⟩ := mem_iUnion.mp hxU
      have hxK : x ∉ K i := fun hh => hx (Or.inr (mem_iUnion.mpr ⟨i,hh⟩))
      have hxi' := hsub i ⟨x,⟨hxi,hxK⟩,rfl⟩
      exact mem_iUnion.mpr ⟨a i,mem_iUnion.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),hxi'⟩⟩
  · exact mem_iUnion.mpr ⟨a i,mem_iUnion.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),ha i⟩⟩

private theorem old_dense {U : I → Set X} (hU : IsExteriorPartition U) : DenseRange (old U) := by
  intro z
  rcases old_or_endpoint z with ⟨x,rfl⟩ | ⟨i,rfl⟩
  · exact subset_closure (mem_range_self x)
  · rw [mem_closure_iff]
    intro O hO hi
    obtain ⟨K,hK,hsub⟩ := ((open_iff O).mp hO).2 i hi
    obtain ⟨x,hx,hxK⟩ := not_subset.mp (hU.escapes i K hK)
    exact ⟨old U x,hsub ⟨x,⟨hx,hxK⟩,rfl⟩,mem_range_self x⟩

/-- Math Workspace anchor: h-a07ea3966139337e
This specific topology is a compact Hausdorff compactification whenever
the actual exterior partition has finitely many labels. -/
theorem sector_compactification [Finite I] [T2Space X] [LocallyCompactSpace X]
    {U : I → Set X} (hU : IsExteriorPartition U) :
    CompactSpace (SectorSpace U) ∧ T2Space (SectorSpace U) ∧ IsDenseEmbedding (old U) :=
  ⟨sector_compact hU,sector_t2 hU,
    ⟨⟨(old_isOpenEmbedding U).isInducing,old_dense hU⟩,old_injective U⟩⟩

/-- The actual remainder is indexed bijectively by I. -/
noncomputable def remainderEquiv (U : I → Set X) : I ≃ ↥((range (old U))ᶜ) :=
  Equiv.ofBijective (fun i => ⟨endpoint U i,by rintro ⟨x,hx⟩; exact old_ne_endpoint U x i hx⟩)
    ⟨fun i j h => endpoint_injective U (congrArg Subtype.val h), by
      rintro ⟨z,hz⟩
      rcases old_or_endpoint z with ⟨x,hx⟩ | ⟨i,hi⟩
      · exact (hz ⟨x,hx⟩).elim
      · exact ⟨i,Subtype.ext hi⟩⟩

omit [TopologicalSpace X] in
/-- Math Workspace anchor: h-a07ea3966139337e
If the index type is finite, the remainder has exactly that cardinality. -/
theorem remainder_card [Finite I] (U : I → Set X) :
    Nat.card ↥((range (old U))ᶜ) = Nat.card I :=
  Nat.card_congr (remainderEquiv U).symm

end MathLibrary.Topology.FiniteRemainderSectors
