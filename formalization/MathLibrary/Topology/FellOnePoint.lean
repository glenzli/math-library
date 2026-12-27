import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Sets.VietorisTopology

/-!
# The Fell hyperspace inside the Vietoris hyperspace of the one-point compactification
-/

open Set Topology TopologicalSpace
open scoped OnePoint

namespace MathLibrary.Topology.FellOnePoint

/-- Closed subsets, including the empty set. We use a separate type to attach the
Fell topology without replacing Mathlib's existing topology on closed subsets. -/
@[ext] structure Fell (X : Type*) [TopologicalSpace X] where
  carrier : Set X
  closed : IsClosed carrier

/-- Actual hit-open/miss-compact subbase. -/
def fellSubbase (X : Type*) [TopologicalSpace X] : Set (Set (Fell X)) :=
  (fun U : Set X => {F : Fell X | (F.carrier ∩ U).Nonempty}) '' {U | IsOpen U} ∪
  (fun K : Set X => {F : Fell X | Disjoint F.carrier K}) '' {K | IsCompact K}

instance instFellTopology (X : Type*) [TopologicalSpace X] : TopologicalSpace (Fell X) :=
  generateFrom (fellSubbase X)

private theorem hit_open {X : Type*} [TopologicalSpace X] {U : Set X} (h : IsOpen U) :
    IsOpen {F : Fell X | (F.carrier ∩ U).Nonempty} :=
  isOpen_generateFrom_of_mem (.inl ⟨U, h, rfl⟩ : _ ∈ fellSubbase X)

private theorem miss_open {X : Type*} [TopologicalSpace X] {K : Set X} (h : IsCompact K) :
    IsOpen {F : Fell X | Disjoint F.carrier K} :=
  isOpen_generateFrom_of_mem (.inr ⟨K, h, rfl⟩ : _ ∈ fellSubbase X)

private def withInfinity {X : Type*} [TopologicalSpace X] (F : Fell X) :
    Set (OnePoint X) :=
  ((↑) : X → OnePoint X) '' F.carrier ∪ {∞}

private theorem infty_mem {X : Type*} [TopologicalSpace X] (F : Fell X) :
    (∞ : OnePoint X) ∈ withInfinity F := by
  exact Or.inr (mem_singleton _)

private theorem coe_mem {X : Type*} [TopologicalSpace X] (F : Fell X) (x : X) :
    (x : OnePoint X) ∈ withInfinity F ↔ x ∈ F.carrier := by
  simp [withInfinity, OnePoint.coe_injective.eq_iff]

private def compactImage {X : Type*} [TopologicalSpace X] (F : Fell X) :
    NonemptyCompacts (OnePoint X) :=
  ⟨⟨withInfinity F, ((OnePoint.isClosed_iff_of_mem (infty_mem F)).mpr (by
    convert F.closed using 1
    ext x
    exact coe_mem F x)).isCompact⟩, ⟨∞, infty_mem F⟩⟩

/-- The Vietoris subspace of nonempty compact sets containing the extra point. -/
abbrev InfinityCompacts (X : Type*) [TopologicalSpace X] :=
  {C : NonemptyCompacts (OnePoint X) // (∞ : OnePoint X) ∈ (C : Set (OnePoint X))}

private def fellEquiv {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] :
    Fell X ≃ InfinityCompacts X where
  toFun F := ⟨compactImage F, infty_mem F⟩
  invFun C := ⟨((↑) : X → OnePoint X) ⁻¹' (C.val : Set (OnePoint X)),
    C.val.isCompact.isClosed.preimage OnePoint.continuous_coe⟩
  left_inv F := by
    apply Fell.ext
    ext x
    exact coe_mem F x
  right_inv C := by
    apply Subtype.ext
    apply NonemptyCompacts.ext
    ext z
    induction z using OnePoint.rec
    · change (∞ : OnePoint X) ∈ withInfinity _ ↔ (∞ : OnePoint X) ∈ (C.val : Set (OnePoint X))
      exact iff_of_true (infty_mem _) C.property
    · exact coe_mem _ _

private theorem continuous_fellEquiv {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] :
    Continuous (fellEquiv : Fell X → InfinityCompacts X) := by
  rw [continuous_induced_rng]
  change Continuous (compactImage : Fell X → NonemptyCompacts (OnePoint X))
  rw [NonemptyCompacts.topology, continuous_induced_rng]
  change @Continuous _ _ _ (TopologicalSpace.vietoris _) withInfinity
  rw [TopologicalSpace.vietoris, continuous_generateFrom_iff]
  rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
  · by_cases hi : (∞ : OnePoint X) ∈ U
    · have hK : IsCompact (((↑) : X → OnePoint X) ⁻¹' U)ᶜ :=
        ((OnePoint.isOpen_iff_of_mem hi).mp hU).2
      have hEq : withInfinity ⁻¹' U.powerset =
          {F : Fell X | Disjoint F.carrier (((↑) : X → OnePoint X) ⁻¹' U)ᶜ} := by
        ext F
        change withInfinity F ⊆ U ↔ Disjoint F.carrier (((↑) : X → OnePoint X) ⁻¹' U)ᶜ
        rw [Set.disjoint_left]
        constructor
        · intro h x hx hnot
          exact hnot (h ((coe_mem F x).mpr hx))
        · intro h z hz
          rcases hz with ⟨x, hx, rfl⟩ | hz
          · by_contra hu
            exact h hx hu
          · simpa only [mem_singleton_iff.mp hz] using hi
      rw [hEq]
      exact miss_open hK
    · have hEq : withInfinity ⁻¹' U.powerset = (∅ : Set (Fell X)) := by
        ext F
        change (withInfinity F ⊆ U) ↔ False
        exact ⟨fun h => hi (h (infty_mem F)), False.elim⟩
      rw [hEq]
      exact isOpen_empty
  · by_cases hi : (∞ : OnePoint X) ∈ U
    · have hEq : withInfinity ⁻¹' {s | (s ∩ U).Nonempty} = (univ : Set (Fell X)) := by
        ext F
        change (withInfinity F ∩ U).Nonempty ↔ True
        exact iff_true_intro ⟨∞, infty_mem F, hi⟩
      rw [hEq]
      exact isOpen_univ
    · have hEq : withInfinity ⁻¹' {s | (s ∩ U).Nonempty} =
          {F : Fell X | (F.carrier ∩ (((↑) : X → OnePoint X) ⁻¹' U)).Nonempty} := by
        ext F
        change (withInfinity F ∩ U).Nonempty ↔
          (F.carrier ∩ (((↑) : X → OnePoint X) ⁻¹' U)).Nonempty
        constructor
        · rintro ⟨z, hzF, hzU⟩
          rcases hzF with ⟨x, hx, rfl⟩ | hz
          · exact ⟨x, hx, hzU⟩
          · exact (hi (mem_singleton_iff.mp hz ▸ hzU)).elim
        · rintro ⟨x, hx, hu⟩
          exact ⟨(x : OnePoint X), (coe_mem F x).mpr hx, hu⟩
      rw [hEq]
      exact hit_open (OnePoint.continuous_coe.isOpen_preimage _ hU)

private theorem continuous_fellEquiv_symm {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] :
    Continuous ((fellEquiv : Fell X ≃ InfinityCompacts X).symm) := by
  change @Continuous _ _ _ (generateFrom (fellSubbase X)) _
  rw [continuous_generateFrom_iff]
  rintro _ (⟨U, hU, rfl⟩ | ⟨K, hK, rfl⟩)
  · have ho : IsOpen (((↑) : X → OnePoint X) '' U) :=
        OnePoint.isOpen_image_coe.mpr hU
    have hEq : fellEquiv.symm ⁻¹' {F : Fell X | (F.carrier ∩ U).Nonempty} =
        Subtype.val ⁻¹' {C : NonemptyCompacts (OnePoint X) |
          ((C : Set (OnePoint X)) ∩ ((↑) : X → OnePoint X) '' U).Nonempty} := by
      ext C
      change ((((↑) : X → OnePoint X) ⁻¹' (C.val : Set (OnePoint X))) ∩ U).Nonempty ↔
        ((C.val : Set (OnePoint X)) ∩ (((↑) : X → OnePoint X) '' U)).Nonempty
      constructor
      · rintro ⟨x, hx, hu⟩
        exact ⟨(x : OnePoint X), hx, ⟨x, hu, rfl⟩⟩
      · rintro ⟨_, hz, x, hx, rfl⟩
        exact ⟨x, hz, hx⟩
    rw [hEq]
    exact (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen ho).preimage continuous_subtype_val
  · have ho : IsOpen ((((↑) : X → OnePoint X) '' K)ᶜ) :=
        (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hEq : fellEquiv.symm ⁻¹' {F : Fell X | Disjoint F.carrier K} =
        Subtype.val ⁻¹' {C : NonemptyCompacts (OnePoint X) |
          (C : Set (OnePoint X)) ⊆ (((↑) : X → OnePoint X) '' K)ᶜ} := by
      ext C
      change Disjoint (((↑) : X → OnePoint X) ⁻¹' (C.val : Set (OnePoint X))) K ↔
        (C.val : Set (OnePoint X)) ⊆ (((↑) : X → OnePoint X) '' K)ᶜ
      rw [Set.disjoint_left]
      constructor
      · intro h z hz hzi
        obtain ⟨x, hx, rfl⟩ := hzi
        exact h hz hx
      · intro h x hx hxK
        exact (h hx) ⟨x, hxK, rfl⟩
    rw [hEq]
    exact (NonemptyCompacts.isOpen_subsets_of_isOpen ho).preimage continuous_subtype_val

/-- Math Workspace anchor: h-ee732108a54efd0f
The actual Fell hyperspace is homeomorphic to the Vietoris subspace of
nonempty compact sets in the one-point compactification containing infinity.
The homeomorphism sends F precisely to its embedded image with infinity adjoined. -/
theorem exists_fell_onePoint_homeomorph {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] :
    ∃ e : Fell X ≃ₜ InfinityCompacts X, ∀ F,
      ((e F).val : Set (OnePoint X)) =
        ((↑) : X → OnePoint X) '' F.carrier ∪ {∞} := by
  exact ⟨⟨fellEquiv, continuous_fellEquiv, continuous_fellEquiv_symm⟩, fun _ => rfl⟩

end MathLibrary.Topology.FellOnePoint
