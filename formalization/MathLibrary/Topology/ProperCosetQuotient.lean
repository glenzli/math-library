import MathLibrary.Topology.BiinvariantCosetMetric
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Properness and nearest representatives of a metric coset quotient

The metric is precisely the infimum quotient metric established in
194.1. A nearest point in a closed quotient fiber exists by the
standard proper-space theorem, so the image formula holds for closed
balls and gives genuine properness of the coset quotient.
-/

open Set Topology Metric
open MathLibrary.Topology.BiinvariantCosetMetric

namespace MathLibrary.Topology.ProperCosetQuotient

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [ProperSpace G]
variable (H : Subgroup G) (hright : ∀ a x y : G, dist (x * a) (y * a) = dist x y)
variable (hH : IsClosed (H : Set G))

/-- The actual infimum over the subgroup is attained.
Math Workspace anchor: h-7dc9424d5a223757
-/
theorem exists_nearest_representative (x y : G) :
    letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
    ∃ h : H, dist (QuotientGroup.mk x : G ⧸ H) (QuotientGroup.mk y) =
      dist x (y * (h : G)) := by
  let s : Set G := range (fun h : H => y * (h : G))
  have hs : IsClosed s := by
    change IsClosed (range (fun h : H => y * (h : G)))
    convert isClosedMap_mul_left y (H : Set G) hH using 1
    ext z
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h, h.property, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨h, hh⟩, rfl⟩
  have hn : s.Nonempty := range_nonempty _
  have he : cosetDist H (QuotientGroup.mk x) (QuotientGroup.mk y) = infDist x s := by
    apply eq_of_forall_gt_iff
    intro r
    rw [cosetDist_mk_lt_iff H hright, infDist_lt_iff hn]
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨y * (h : G), ⟨h, rfl⟩, hh⟩
    · rintro ⟨z, ⟨h, rfl⟩, hz⟩
      exact ⟨h, hz⟩
  obtain ⟨z, ⟨h, rfl⟩, hz⟩ := hs.exists_infDist_eq_dist hn x
  exact ⟨h, he.trans hz⟩

/-- The exact image formula for closed balls, not just open balls.
Math Workspace anchor: h-7dc9424d5a223757
-/
theorem closedBall_eq_image (x : G) (r : ℝ) :
    letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
    closedBall (QuotientGroup.mk x : G ⧸ H) r =
      (QuotientGroup.mk : G → G ⧸ H) '' closedBall x r := by
  letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
  ext q
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  constructor
  · intro hy
    obtain ⟨h, hh⟩ := exists_nearest_representative H hright hH x y
    refine ⟨y * (h : G), ?_, mk_mul_subgroup H y h⟩
    rw [mem_closedBall, dist_comm, ← hh, dist_comm]
    exact hy
  · rintro ⟨z, hz, hq⟩
    have hd : dist (QuotientGroup.mk x : G ⧸ H) (QuotientGroup.mk z) ≤ dist x z :=
      cosetDist_le_dist H x z
    rw [hq] at hd
    rw [mem_closedBall, dist_comm]
    exact hd.trans (by simpa [mem_closedBall, dist_comm] using hz)

/-- Every actual closed ball in the quotient is compact.
Math Workspace anchor: h-7dc9424d5a223757
-/
theorem quotient_proper :
    letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
    ProperSpace (G ⧸ H) := by
  letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
  refine ⟨?_⟩
  intro p r
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  rw [closedBall_eq_image H hright hH]
  exact (isCompact_closedBall x r).image QuotientGroup.continuous_mk

end MathLibrary.Topology.ProperCosetQuotient
