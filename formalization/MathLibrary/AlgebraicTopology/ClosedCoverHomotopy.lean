import Mathlib.Topology.Homotopy.Basic

namespace MathLibrary.AlgebraicTopology

open Set Topology unitInterval

/-- Math Workspace anchor: h-070728a0030ccca8. Continuous maps on a finite closed cover
that agree on overlaps have a unique continuous extension to the whole space. -/
theorem existsUnique_continuousMap_finite_closed_cover {ι X Y : Type*} [Finite ι]
    [TopologicalSpace X] [TopologicalSpace Y] (S : ι → Set X)
    (closed : ∀ i, IsClosed (S i)) (cover : (⋃ i, S i) = univ) (g : ∀ i, C(S i, Y))
    (agree : ∀ (i j : ι) (x : X) (hi : x ∈ S i) (hj : x ∈ S j),
      g i ⟨x, hi⟩ = g j ⟨x, hj⟩) :
    ∃! f : C(X, Y), ∀ (i : ι) (x : S i), f x = g i x := by
  let h : X → Y := Set.liftCover S (fun i => (g i : S i → Y)) agree cover
  have continuous_h : Continuous h := by
    refine continuous_iff_isClosed.mpr fun C hC => ?_
    change IsClosed (Set.liftCover S (fun i => (g i : S i → Y)) agree cover ⁻¹' C)
    rw [Set.preimage_liftCover]
    exact isClosed_iUnion_of_finite fun i =>
      (closed i).isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage (g i).continuous)
  have restrictions : ∀ (i : ι) (x : S i), h x = g i x :=
    fun _ x => Set.liftCover_coe x
  refine ⟨⟨h, continuous_h⟩, restrictions, ?_⟩
  intro f hf
  apply ContinuousMap.ext
  intro x
  have hx : x ∈ ⋃ i, S i := by
    rw [cover]
    exact mem_univ x
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact (hf i ⟨x, hi⟩).trans (restrictions i ⟨x, hi⟩).symm

/-- Precomposition of a relative homotopy fixes the inverse image of the fixed subset. -/
def homotopyRel_precomp {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} {A : Set X} (H : f.HomotopyRel g A) (u : C(W, X)) :
    (f.comp u).HomotopyRel (g.comp u) (u ⁻¹' A) where
  toHomotopy := H.toHomotopy.compContinuousMap u
  prop' t w hw := H.eq_fst t (show u w ∈ A from hw)

theorem homotopyRel_precomp_apply {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} {A : Set X} (H : f.HomotopyRel g A) (u : C(W, X))
    (t : I) (w : W) : homotopyRel_precomp H u (t, w) = H (t, u w) := rfl

/-- Math Workspace anchor: h-a2491a46a5409a17. Precomposition preserves relative
homotopy, with the fixed subset pulled back along the precomposing map. -/
theorem homotopicRel_precomp {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} {A : Set X} (h : f.HomotopicRel g A) (u : C(W, X)) :
    (f.comp u).HomotopicRel (g.comp u) (u ⁻¹' A) :=
  h.map (fun H => homotopyRel_precomp H u)

end MathLibrary.AlgebraicTopology
