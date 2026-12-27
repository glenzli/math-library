import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.DenseEmbedding

/-!
# The diagonal-closure supremum of compactifications
-/

open Set Filter Topology TopologicalSpace Function

namespace MathLibrary.Topology.CompactificationDiagonalJoin

/-- The compactification comparison relation: the right-hand embedding
admits a continuous map to the left-hand embedding, preserving the source. -/
def Comparison {X A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (i : X → A) (j : X → B) : Prop :=
  ∃ p : B → A, Continuous p ∧ ∀ x, p (j x) = i x

variable {X I : Type*} {K : I → Type*}
    [TopologicalSpace X] [∀ i, TopologicalSpace (K i)]

/-- The actual dependent-product diagonal map. -/
def diagonal (j : ∀ i, X → K i) (x : X) : ∀ i, K i := fun i => j i x

/-- The actual closure of the diagonal image. -/
abbrev JoinSpace (j : ∀ i, X → K i) :=
  ↥(closure (range (diagonal j)))

/-- The canonical source map into the actual diagonal closure. -/
def joinUnit (j : ∀ i, X → K i) (x : X) : JoinSpace j :=
  ⟨diagonal j x, subset_closure (mem_range_self x)⟩

private theorem continuous_diagonal {j : ∀ i, X → K i} (hj : ∀ i, Continuous (j i)) :
    Continuous (diagonal j) := continuous_pi hj

private theorem diagonal_embedding [Nonempty I] {j : ∀ i, X → K i}
    (hj : ∀ i, IsDenseEmbedding (j i)) : IsEmbedding (diagonal j) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hc : Continuous (diagonal j) := continuous_diagonal (fun k => (hj k).continuous)
  have he : IsEmbedding ((fun f : ∀ i, K i => f i) ∘ diagonal j) := (hj i).isEmbedding
  exact IsEmbedding.of_comp hc (continuous_apply i) he

/-- Math Workspace anchor: h-1ec578cab4595f09
The diagonal closure is a genuine compact Hausdorff compactification for
a nonempty indexed family of such compactifications. -/
theorem diagonalJoin_compactification [Nonempty I] [∀ i, CompactSpace (K i)]
    [∀ i, T2Space (K i)] {j : ∀ i, X → K i} (hj : ∀ i, IsDenseEmbedding (j i)) :
    CompactSpace (JoinSpace j) ∧ T2Space (JoinSpace j) ∧ IsDenseEmbedding (joinUnit j) := by
  have hc : Continuous (joinUnit j) :=
    (continuous_diagonal fun i => (hj i).continuous).subtype_mk _
  have he : IsEmbedding (joinUnit j) :=
    IsEmbedding.of_comp hc continuous_subtype_val (diagonal_embedding hj)
  let h : range (diagonal j) ⊆ closure (range (diagonal j)) := subset_closure
  have hd : DenseRange (Set.inclusion h) := (denseRange_inclusion_iff h).mpr subset_rfl
  have hdj : DenseRange (joinUnit j) :=
    hd.comp Set.rangeFactorization_surjective.denseRange (continuous_inclusion h)
  exact ⟨isCompact_iff_compactSpace.mp isClosed_closure.isCompact, inferInstance,
    ⟨⟨he.isInducing, hdj⟩, he.injective⟩⟩

omit [TopologicalSpace X] in
/-- Math Workspace anchor: h-1ec578cab4595f09
Each coordinate of the diagonal closure is a continuous comparison map
to the corresponding compactification. -/
theorem diagonalJoin_upper_bound (j : ∀ i, X → K i) (i : I) :
    Comparison (j i) (joinUnit j) :=
  ⟨fun z => z.val i, (continuous_apply i).comp continuous_subtype_val, fun _ => rfl⟩

omit [TopologicalSpace X] in
/-- Math Workspace anchor: h-1ec578cab4595f09
A continuous family of comparisons from a space with dense original
source factors through the actual diagonal closure. The factorization
with the specified coordinates is unique. -/
theorem diagonalJoin_lift {L : Type*} [TopologicalSpace L] {k : X → L}
    (hk : DenseRange k) {j : ∀ i, X → K i} (p : ∀ i, L → K i)
    (hp : ∀ i, Continuous (p i)) (hcomp : ∀ i x, p i (k x) = j i x) :
    ∃! q : L → JoinSpace j, Continuous q ∧ (∀ x, q (k x) = joinUnit j x) ∧
      ∀ i z, (q z).val i = p i z := by
  let P (z : L) : ∀ i, K i := fun i => p i z
  have hP : Continuous P := continuous_pi hp
  have hPk (x : X) : P (k x) = diagonal j x := funext fun i => hcomp i x
  have hs : range k ⊆ P ⁻¹' closure (range (diagonal j)) := by
    rintro _ ⟨x, rfl⟩
    change P (k x) ∈ closure (range (diagonal j))
    rw [hPk]
    exact subset_closure (mem_range_self x)
  have hsub : closure (range k) ⊆ P ⁻¹' closure (range (diagonal j)) :=
    closure_minimal hs (isClosed_closure.preimage hP)
  have hmem (z : L) : P z ∈ closure (range (diagonal j)) := by
    rw [hk.closure_range] at hsub
    exact hsub (mem_univ z)
  let q (z : L) : JoinSpace j := ⟨P z, hmem z⟩
  have hq : Continuous q := hP.subtype_mk _
  refine ⟨q, ⟨hq, fun x => Subtype.ext (hPk x), fun _ _ => rfl⟩, ?_⟩
  intro q' hq'
  funext z
  apply Subtype.ext
  exact funext fun i => hq'.2.2 i z

omit [TopologicalSpace X] in
/-- Math Workspace anchor: h-1ec578cab4595f09
In the specified comparison order, the actual diagonal closure is a least
upper bound among compactifications. The universal comparison holds more
generally for spaces with dense source image. -/
theorem diagonalJoin_isLub (j : ∀ i, X → K i) :
    (∀ i, Comparison (j i) (joinUnit j)) ∧
      ∀ {L : Type*} [TopologicalSpace L] {k : X → L}, DenseRange k →
        (∀ i, Comparison (j i) k) → Comparison (joinUnit j) k := by
  refine ⟨diagonalJoin_upper_bound j, ?_⟩
  intro L _ k hk h
  choose p hp hc using h
  obtain ⟨q, hq, _⟩ := diagonalJoin_lift hk p hp hc
  exact ⟨q,hq.1,hq.2.1⟩

end MathLibrary.Topology.CompactificationDiagonalJoin
