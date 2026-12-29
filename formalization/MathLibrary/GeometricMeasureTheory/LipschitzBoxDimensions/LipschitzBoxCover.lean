import MathLibrary.GeometricMeasureTheory.BoxCovers.EuclideanBoxDimension
import Mathlib.Topology.MetricSpace.Lipschitz

namespace MathLibrary.GeometricMeasureTheory

open Set Metric

/-- Intersect a real minimum diameter cover with the domain of the
Lipschitz estimate before taking the images of its pieces.

Math Workspace anchor: h-7ed438c766002822
-/
theorem diameterCoveringNumber_image_le_of_lipschitzOn {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (f : X → Y) {E : Set X} (hE : TotallyBounded E)
    (hne : E.Nonempty) {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    (hf : ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) ≤ L * dist x y) :
    diameterCoveringNumber (L*r) (f '' E) ≤ diameterCoveringNumber r E := by
  classical
  obtain ⟨x0,hx0⟩ := hne
  obtain ⟨U,hU⟩ := exists_minimal_diameterCover hr hE
  rw [diameterCover_iff hr.le] at hU
  let V (i : Fin (diameterCoveringNumber r E)) : Set Y :=
    if (U i ∩ E).Nonempty then f '' (U i ∩ E) else {f x0}
  apply diameterCoveringNumber_le_of_cover (U := V)
  rw [diameterCover_iff (mul_nonneg hL hr.le)]
  refine ⟨?_,?_⟩
  · rintro y ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.1 (hU.1 hx)
    have hIE : (U i ∩ E).Nonempty := ⟨x,hi,hx⟩
    exact mem_iUnion.2 ⟨i,by simpa only [V,if_pos hIE] using
        (show f x ∈ f '' (U i ∩ E) from ⟨x,⟨hi,hx⟩,rfl⟩)⟩
  · intro i
    by_cases hi : (U i ∩ E).Nonempty
    · simpa only [V,if_pos hi] using
        (show (f '' (U i ∩ E)).Nonempty ∧
            ∀ x ∈ f '' (U i ∩ E), ∀ y ∈ f '' (U i ∩ E), dist x y ≤ L*r from by
          refine ⟨hi.image f,?_⟩
          rintro _ ⟨x,⟨hxU,hxE⟩,rfl⟩ _ ⟨y,⟨hyU,hyE⟩,rfl⟩
          exact (hf x hxE y hyE).trans (mul_le_mul_of_nonneg_left (hU.2 i |>.2 x hxU y hyU) hL))
    · simp only [V,if_neg hi, singleton_nonempty, mem_singleton_iff, true_and]
      intro x hx y hy
      rw [hx,hy,dist_self]
      exact mul_nonneg hL hr.le

end MathLibrary.GeometricMeasureTheory
