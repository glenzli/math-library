import MathLibrary.Topology.PersistenceStability.RipsStability
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Hausdorff stability of finite Rips barcodes in a common metric space
-/

namespace MathLibrary.Topology.Persistence.Stability

open PersistenceStability RipsStages

universe u

noncomputable section

variable {Z : Type u} [MetricSpace Z]

/-- An ambient point in the first cloud has a nearest point in the second cloud,
and the attained distance is at most their Hausdorff distance.

Math Workspace anchor: h-622ac626da3626a6 -/
theorem exists_nearest_point_le_hausdorffDist (A B : Finset Z) (hB : B.Nonempty) {x : Z}
    (hx : x ∈ A) :
    ∃ y ∈ B, dist x y = Metric.infDist x (B : Set Z) ∧
      dist x y ≤ Metric.hausdorffDist (A : Set Z) (B : Set Z) := by
  have nonemptyB : (B : Set Z).Nonempty := Finset.coe_nonempty.mpr hB
  have finite_distance := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (show (A : Set Z).Nonempty from ⟨x, hx⟩) nonemptyB
      A.finite_toSet.isBounded B.finite_toSet.isBounded
  obtain ⟨y, hy, nearest⟩ := B.finite_toSet.isCompact.exists_infDist_eq_dist nonemptyB x
  refine ⟨y, hy, nearest.symm, ?_⟩
  rw [← nearest]
  exact Metric.infDist_le_hausdorffDist_of_mem (show x ∈ (A : Set Z) from hx) finite_distance

variable (A B : Finset Z) [Nonempty (A : Set Z)] [Nonempty (B : Set Z)]

/-- The correspondence consisting of all cross-cloud pairs whose ambient distance
is at most the Hausdorff distance. Each projection is surjective by attainment.

Math Workspace anchor: h-622ac626da3626a6 -/
def hausdorff_correspondence : Rips.Correspondence (A : Set Z) (B : Set Z) where
  points := {p | dist (p.1 : Z) (p.2 : Z) ≤ Metric.hausdorffDist (A : Set Z) (B : Set Z)}
  fst_surjective x := by
    have nonemptyB : B.Nonempty := Finset.nonempty_coe_sort.mp ‹Nonempty (B : Set Z)›
    obtain ⟨y, hy, _, bound⟩ := exists_nearest_point_le_hausdorffDist A B nonemptyB x.property
    exact ⟨⟨(x, ⟨y, hy⟩), bound⟩, rfl⟩
  snd_surjective y := by
    have nonemptyA : A.Nonempty := Finset.nonempty_coe_sort.mp ‹Nonempty (A : Set Z)›
    obtain ⟨x, hx, _, bound⟩ := exists_nearest_point_le_hausdorffDist B A nonemptyA y.property
    have reverse_bound : dist x (y : Z) ≤ Metric.hausdorffDist (A : Set Z) (B : Set Z) := by
      rw [dist_comm x, Metric.hausdorffDist_comm]
      exact bound
    exact ⟨⟨(⟨x, hx⟩, y), reverse_bound⟩, rfl⟩

/-- The discrepancy between the two internal distances is bounded by the sum of
the two cross-cloud distances, hence by twice the Hausdorff distance.

Math Workspace anchor: h-622ac626da3626a6 -/
theorem hausdorff_correspondence_distortion_le :
    (hausdorff_correspondence A B).distortion ≤
      2 * Metric.hausdorffDist (A : Set Z) (B : Set Z) := by
  apply (hausdorff_correspondence A B).distortion_le_of_pair_le
  intro p q
  let x : Z := p.val.1
  let y : Z := p.val.2
  let x' : Z := q.val.1
  let y' : Z := q.val.2
  have first_cross : dist x y ≤ Metric.hausdorffDist (A : Set Z) (B : Set Z) := p.property
  have second_cross : dist x' y' ≤ Metric.hausdorffDist (A : Set Z) (B : Set Z) := q.property
  have through_B := dist_triangle4 x y y' x'
  have through_A := dist_triangle4 y x x' y'
  rw [dist_comm y' x'] at through_B
  rw [dist_comm y x] at through_A
  change |dist x x' - dist y y'| ≤ 2 * Metric.hausdorffDist (A : Set Z) (B : Set Z)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Actual ordinary Rips barcodes of nonempty finite clouds in a common metric
space are at bottleneck distance at most twice the ambient Hausdorff distance.
The two vertex orders only choose coordinates for the independently given reductions.

Math Workspace anchor: h-622ac626da3626a6 -/
theorem rips_bottleneck_le_twice_hausdorffDist
    [LinearOrder ↥(A : Set Z)] [LinearOrder ↥(B : Set Z)] {F : Type u} [Field F] (k : ℕ)
    (left : (ripsFilteredBoundary (dist : ↥(A : Set Z) → ↥(A : Set Z) → ℝ) F).Reduction)
    (right : (ripsFilteredBoundary (dist : ↥(B : Set Z) → ↥(B : Set Z) → ℝ) F).Reduction) :
    bottleneck (rips_barcode left k) (rips_barcode right k) ≤
      ((2 * Metric.hausdorffDist (A : Set Z) (B : Set Z) : ℝ) : WithTop ℝ) :=
  (correspondence_rips_bottleneck_le (hausdorff_correspondence A B) k left right).trans
    (WithTop.coe_le_coe.mpr (hausdorff_correspondence_distortion_le A B))

end

end MathLibrary.Topology.Persistence.Stability
