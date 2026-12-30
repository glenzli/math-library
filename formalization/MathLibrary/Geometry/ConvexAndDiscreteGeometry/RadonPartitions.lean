import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set

private theorem radon_partition_of_vectorSpan_finrank_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {r : ℕ} (p : Fin (r + 2) → E) (hdim : Module.finrank ℝ (vectorSpan ℝ (range p)) ≤ r) :
    ∃ I J : Set (Fin (r + 2)), Disjoint I J ∧ I ∪ J = univ ∧ I.Nonempty ∧ J.Nonempty ∧
      (convexHull ℝ (p '' I) ∩ convexHull ℝ (p '' J)).Nonempty := by
  have hdep : ¬ AffineIndependent ℝ p :=
    (finrank_vectorSpan_le_iff_not_affineIndependent ℝ p (Fintype.card_fin _)).mp hdim
  obtain ⟨I, h⟩ := Convex.radon_partition (𝕜 := ℝ) hdep
  refine ⟨I, Iᶜ, disjoint_compl_right, union_compl_self _, ?_, ?_, h⟩
  · by_contra hI
    have heq := not_nonempty_iff_eq_empty.mp hI
    simpa [heq] using h.mono inter_subset_left
  · by_contra hJ
    have heq := not_nonempty_iff_eq_empty.mp hJ
    simpa [heq] using h.mono inter_subset_right

/--
If the points lie in an affine subspace of direction dimension at most r,
any r + 2 indexed points admit a Radon partition into two nonempty parts.
Math Workspace anchor: h-56737b394ffcfa73
-/
theorem radon_partition_affineSubspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {r : ℕ} (p : Fin (r + 2) → E) {S : AffineSubspace ℝ E}
    (hS : Module.finrank ℝ S.direction ≤ r) (hp : ∀ i, p i ∈ S) :
    ∃ I J : Set (Fin (r + 2)), Disjoint I J ∧ I ∪ J = univ ∧ I.Nonempty ∧ J.Nonempty ∧
      (convexHull ℝ (p '' I) ∩ convexHull ℝ (p '' J)).Nonempty := by
  have hspan : vectorSpan ℝ (range p) ≤ S.direction := by
    rw [← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.mpr (range_subset_iff.mpr hp))
  exact radon_partition_of_vectorSpan_finrank_le p ((Submodule.finrank_mono hspan).trans hS)

/--
The ambient Euclidean dimension gives the Radon bound for any d + 2 indexed points.
Math Workspace anchor: h-56737b394ffcfa73
-/
theorem radon_partition_euclidean (d : ℕ) (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) :
    ∃ I J : Set (Fin (d + 2)), Disjoint I J ∧ I ∪ J = univ ∧ I.Nonempty ∧ J.Nonempty ∧
      (convexHull ℝ (p '' I) ∩ convexHull ℝ (p '' J)).Nonempty := by
  apply radon_partition_of_vectorSpan_finrank_le
  exact (Submodule.finrank_le (vectorSpan ℝ (range p))).trans_eq finrank_euclideanSpace_fin

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
