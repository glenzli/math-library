import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Homeomorph.Lemmas
import MathLibrary.Topology.FiniteRemainderSectors

/-!
# Recovering the exterior partition of a finite-remainder compactification
-/

open Set Filter Topology TopologicalSpace Function
open MathLibrary.Topology.FiniteRemainderSectors

namespace MathLibrary.Topology.FiniteRemainderConverse

variable {X I Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The actual neighborhoods in the given compactification, expressed via
its source embedding and its enumeration of remainder points. -/
def existingBasic (e : X → Y) (xi : I → Y) (U : I → Set X) (i : I) (K : Set X) : Set Y :=
  {xi i} ∪ e '' (U i \ K)

private theorem exists_disjoint_closure_neighborhoods [Finite I] [CompactSpace Y] [T2Space Y]
    {xi : I → Y} (hxi : Injective xi) :
    ∃ W : I → Set Y, (∀ i, IsOpen (W i) ∧ xi i ∈ W i) ∧
      Pairwise (fun i j => Disjoint (closure (W i)) (closure (W j))) := by
  classical
  obtain ⟨V,hV,hdis⟩ := (finite_range xi).t2_separation
  have hs (i : I) : ∃ W : Set Y, IsOpen W ∧ xi i ∈ W ∧ closure W ⊆ V (xi i) := by
    obtain ⟨W,hW,hin,hsub⟩ := normal_exists_closure_subset
      (s := {xi i}) isClosed_singleton (hV (xi i)).2
      (singleton_subset_iff.mpr (hV (xi i)).1)
    exact ⟨W,hW,singleton_subset_iff.mp hin,hsub⟩
  choose W hW hmem hsub using hs
  refine ⟨W,fun i => ⟨hW i,hmem i⟩,?_⟩
  intro i j hij
  exact (hdis (mem_range_self i) (mem_range_self j) (hxi.ne hij)).mono (hsub i) (hsub j)

private theorem compact_pullback {e : X → Y} (he : IsEmbedding e) {A : Set Y}
    (hA : IsCompact A) (hr : A ⊆ range e) : IsCompact (e ⁻¹' A) := by
  apply he.isCompact_iff.mpr
  rwa [image_preimage_eq_of_subset hr]

/-- Math Workspace anchor: h-1752407d3de947d8
From an arbitrary compact Hausdorff compactification with a finite
enumeration of the actual remainder, recover an exterior partition whose
actual neighborhoods are a basis in the original given compactification. -/
theorem exists_exterior_partition [Finite I] [CompactSpace Y] [T2Space Y]
    {e : X → Y} (he : IsDenseEmbedding e) {xi : I → Y} (hxi : Injective xi)
    (hr : range xi = (range e)ᶜ) :
    ∃ U : I → Set X, IsExteriorPartition U ∧
      ∀ i, (𝓝 (xi i)).HasBasis (fun K : Set X => IsCompact K) (existingBasic e xi U i) := by
  classical
  obtain ⟨W,hW,hdis⟩ := exists_disjoint_closure_neighborhoods hxi
  let U (i : I) : Set X := e ⁻¹' W i
  have hxiR (i : I) : xi i ∉ range e := by
    have h : xi i ∈ range xi := mem_range_self i
    rwa [hr] at h
  have hsep (i j : I) (hij : j ≠ i) : xi j ∉ closure (W i) := by
    intro h
    exact (Set.disjoint_left.mp (hdis hij.symm)) h (subset_closure (hW j).2)
  have hWxi (i j : I) (h : xi j ∈ W i) : j = i := by
    by_contra hn
    exact hsep i j hn (subset_closure h)
  have hpair : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    exact (Set.disjoint_left.mp (hdis hij)) (subset_closure hx) (subset_closure hy)
  have hcore : IsCompact ((⋃ i, U i)ᶜ) := by
    let A : Set Y := (⋃ i, W i)ᶜ
    have hA : IsCompact A := (isOpen_iUnion fun i => (hW i).1).isClosed_compl.isCompact
    have hAr : A ⊆ range e := by
      intro y hy
      by_contra hn
      have h : y ∈ range xi := by rw [hr]; exact hn
      obtain ⟨i,rfl⟩ := h
      exact hy (mem_iUnion.mpr ⟨i,(hW i).2⟩)
    have heq : (⋃ i, U i)ᶜ = e ⁻¹' A := by
      rw [preimage_compl,preimage_iUnion]
    rw [heq]
    exact compact_pullback he.isEmbedding hA hAr
  have hescape (i : I) (K : Set X) (hK : IsCompact K) : ¬ U i ⊆ K := by
    intro hsub
    have hc : IsClosed (e '' K) := (hK.image he.continuous).isClosed
    have hnot : xi i ∉ e '' K := fun hh => hxiR i (image_subset_range _ _ hh)
    obtain ⟨y,hy,hyR⟩ := he.dense.inter_open_nonempty
      (W i ∩ (e '' K)ᶜ) ((hW i).1.inter hc.isOpen_compl) ⟨xi i,(hW i).2,hnot⟩
    obtain ⟨x,rfl⟩ := hyR
    exact hy.2 ⟨x,hsub hy.1,rfl⟩
  have hpartition : IsExteriorPartition U :=
    ⟨fun i => (hW i).1.preimage he.continuous,hpair,hcore,hescape⟩
  have hbasic (i : I) (K : Set X) :
      existingBasic e xi U i K = W i \ e '' K := by
    ext y
    constructor
    · rintro (h | ⟨x,hx,rfl⟩)
      · rw [mem_singleton_iff.mp h]
        exact ⟨(hW i).2,fun hh => hxiR i (image_subset_range _ _ hh)⟩
      · refine ⟨hx.1,?_⟩
        rintro ⟨z,hz,hz'⟩
        exact hx.2 ((he.injective hz') ▸ hz)
    · intro hy
      by_cases h : y ∈ range e
      · obtain ⟨x,rfl⟩ := h
        exact Or.inr ⟨x,⟨hy.1,fun hx => hy.2 ⟨x,hx,rfl⟩⟩,rfl⟩
      · have hxir : y ∈ range xi := by rw [hr]; exact h
        obtain ⟨j,rfl⟩ := hxir
        exact Or.inl (congrArg xi (hWxi i j hy.1))
  refine ⟨U,hpartition,fun i => ⟨fun O => ⟨?_,?_⟩⟩⟩
  · intro hO
    obtain ⟨V,hVO,hV,hiV⟩ := mem_nhds_iff.mp hO
    let A : Set Y := closure (W i) \ V
    have hA : IsCompact A := (isClosed_closure.sdiff hV).isCompact
    have hAr : A ⊆ range e := by
      intro y hy
      by_contra hn
      have h : y ∈ range xi := by rw [hr]; exact hn
      obtain ⟨j,rfl⟩ := h
      by_cases hij : j = i
      · exact hy.2 (hij ▸ hiV)
      · exact hsep i j hij hy.1
    let K : Set X := e ⁻¹' A
    have hK : IsCompact K := compact_pullback he.isEmbedding hA hAr
    refine ⟨K,hK,?_⟩
    rw [hbasic i K, image_preimage_eq_of_subset hAr]
    intro y hy
    apply hVO
    by_contra hn
    exact hy.2 ⟨subset_closure hy.1,hn⟩
  · rintro ⟨K,hK,hsub⟩
    have hB : IsOpen (existingBasic e xi U i K) := by
      rw [hbasic i K]
      exact (hW i).1.sdiff (hK.image he.continuous).isClosed
    exact mem_of_superset (hB.mem_nhds (Or.inl rfl)) hsub

private def comparisonMap (e : X → Y) (xi : I → Y) (U : I → Set X) :
    SectorSpace U → Y := fun z => Sum.elim e xi z

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem comparisonMap_bijective {e : X → Y} (he : Injective e) {xi : I → Y}
    (hxi : Injective xi) (hr : range xi = (range e)ᶜ) (U : I → Set X) :
    Bijective (comparisonMap e xi U) := by
  have hne (x : X) (i : I) : e x ≠ xi i := by
    intro h
    have hh : xi i ∈ range xi := mem_range_self i
    rw [hr] at hh
    exact hh ⟨x,h⟩
  refine ⟨?_,?_⟩
  · intro a b hab
    rcases old_or_endpoint a with ⟨x,rfl⟩ | ⟨i,rfl⟩
    · rcases old_or_endpoint b with ⟨y,rfl⟩ | ⟨j,rfl⟩
      · exact congrArg (old U) (he hab)
      · exact (hne x j hab).elim
    · rcases old_or_endpoint b with ⟨y,rfl⟩ | ⟨j,rfl⟩
      · exact (hne y i hab.symm).elim
      · exact congrArg (endpoint U) (hxi hab)
  · intro y
    by_cases h : y ∈ range e
    · obtain ⟨x,rfl⟩ := h
      exact ⟨old U x,rfl⟩
    · have hxir : y ∈ range xi := by rw [hr]; exact h
      obtain ⟨i,rfl⟩ := hxir
      exact ⟨endpoint U i,rfl⟩

/-- Math Workspace anchor: h-1752407d3de947d8
Whenever the recovered basic neighborhoods are a basis in the given
compactification, its topology is homeomorphic to that constructed from
the actual exterior partition, fixing original points and labels. -/
theorem partition_recovers_homeomorph [Finite I] [T2Space X] [LocallyCompactSpace X]
    [T2Space Y] {e : X → Y} (he : IsDenseEmbedding e) {xi : I → Y}
    (hxi : Injective xi) (hr : range xi = (range e)ᶜ) {U : I → Set X}
    (hU : IsExteriorPartition U)
    (hb : ∀ i, (𝓝 (xi i)).HasBasis (fun K : Set X => IsCompact K) (existingBasic e xi U i)) :
    ∃ H : SectorSpace U ≃ₜ Y, (∀ x, H (old U x) = e x) ∧ (∀ i, H (endpoint U i) = xi i) := by
  classical
  let p := comparisonMap e xi U
  have hp : Continuous p := by
    refine continuous_def.mpr (fun O hO => (open_iff _).mpr ⟨hO.preimage he.continuous,?_⟩)
    intro i hi
    change xi i ∈ O at hi
    obtain ⟨K,hK,hsub⟩ := (hb i).mem_iff.mp (hO.mem_nhds hi)
    refine ⟨K,hK,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hsub (Or.inr ⟨x,hx,rfl⟩)
  letI : CompactSpace (SectorSpace U) := (sector_compactification hU).1
  let E := Equiv.ofBijective p (comparisonMap_bijective he.injective hxi hr U)
  let H := Continuous.homeoOfEquivCompactToT2 (f := E) hp
  exact ⟨H,fun _ => rfl,fun _ => rfl⟩

/-- Math Workspace anchor: h-1752407d3de947d8
Every finite-remainder compactification is recovered by an actual exterior
partition, with its exact basic neighborhoods and a source-preserving
homeomorphism to the prescribed original compactification. -/
theorem finite_remainder_classification [Finite I] [T2Space X] [LocallyCompactSpace X]
    [CompactSpace Y] [T2Space Y] {e : X → Y} (he : IsDenseEmbedding e)
    {xi : I → Y} (hxi : Injective xi) (hr : range xi = (range e)ᶜ) :
    ∃ U : I → Set X, IsExteriorPartition U ∧
      (∀ i, (𝓝 (xi i)).HasBasis (fun K : Set X => IsCompact K) (existingBasic e xi U i)) ∧
      ∃ H : SectorSpace U ≃ₜ Y, (∀ x, H (old U x) = e x) ∧ (∀ i, H (endpoint U i) = xi i) := by
  obtain ⟨U,hU,hb⟩ := exists_exterior_partition he hxi hr
  exact ⟨U,hU,hb,partition_recovers_homeomorph he hxi hr hU hb⟩

end MathLibrary.Topology.FiniteRemainderConverse
