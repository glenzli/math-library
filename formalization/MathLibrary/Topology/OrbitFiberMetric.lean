import MathLibrary.Topology.FiberHausdorffMetric
import MathLibrary.Topology.CompactActionPolishQuotient
import Mathlib.Topology.Algebra.Group.Pointwise

open Set Topology TopologicalSpace Metric Function MulAction

namespace MathLibrary.Topology.OrbitFiberMetric

open FiberHausdorffMetric CompactActionPolishQuotient

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MetricSpace X] [MulAction G X] [ContinuousSMul G X]

local notation "Q" => Quotient (orbitRel G X)
local notation "q" => Quotient.mk (orbitRel G X)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MetricSpace X] [ContinuousSMul G X] in
/-- Fibers of the actual orbit quotient are precisely the corresponding orbits. -/
private theorem orbit_fiber (x : X) :
    q ⁻¹' {q x} = orbit G x := by
  ext y
  change q y = q x ↔ y ∈ orbit G x
  rw [Quotient.eq, orbitRel_apply]

/-- Math Workspace anchor: h-4139fb59f6fa0e38
Compact group action gives the standard proper map used by the general
fiber metric; its openness is the standard orbit quotient open-map theorem. -/
theorem orbitProjection_proper : IsProperMap (q : X → Q) := by
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨continuous_quot_mk, MulAction.isClosedMap_quotient, ?_⟩
  intro b
  induction b using Quotient.inductionOn with
  | _ x =>
    rw [orbit_fiber]
    exact isCompact_range (continuous_id.smul continuous_const)

variable [IsIsometricSMul G X]

omit [IsIsometricSMul G X] in
/-- Math Workspace anchor: h-4139fb59f6fa0e38
The fiber used by the general construction (156.1) is the very same
nonempty compact orbit used for the existing orbit metric (172.3). -/
theorem fiber_eq_quotientOrbit (b : Q) :
    fiber q orbitProjection_proper Quotient.mk_surjective b =
      quotientOrbit (G := G) b := by
  induction b using Quotient.inductionOn with
  | _ x =>
    apply NonemptyCompacts.ext
    rw [coe_fiber, orbit_fiber, quotientOrbit_mk, coe_orbitCompact]

/-- Math Workspace anchor: h-4139fb59f6fa0e38
The (156.1) metric for the orbit quotient is exactly equal as a MetricSpace
structure to the separately established compact-action orbit metric (172.3).
No new competing quotient metric is introduced. -/
theorem fiberMetric_eq_quotientMetric :
    fiberMetric q orbitProjection_proper Quotient.mk_surjective
      isOpenMap_quotient_mk'_mul =
    quotientMetric (G := G) (X := X) := by
  apply MetricSpace.ext
  apply Dist.ext
  funext a b
  change dist (fiber q orbitProjection_proper Quotient.mk_surjective a)
      (fiber q orbitProjection_proper Quotient.mk_surjective b) =
    dist (quotientOrbit (G := G) a) (quotientOrbit (G := G) b)
  rw [fiber_eq_quotientOrbit, fiber_eq_quotientOrbit]

/-- Math Workspace anchor: h-4139fb59f6fa0e38
In the actual general fiber metric (156.1), on the actual quotient, the
distance equals the achieved minimum representative distance. The prior
orbit distance theorem is reused, not reproved. -/
theorem fiberMetric_dist_min (x y : X) :
    ∃ g : G, @dist Q (fiberMetric q orbitProjection_proper Quotient.mk_surjective
        isOpenMap_quotient_mk'_mul).toDist (q x) (q y) = dist x (g • y) ∧
      ∀ h : G, dist x (g • y) ≤ dist x (h • y) := by
  rw [fiberMetric_eq_quotientMetric]
  exact quotientMetric_dist_min x y

end MathLibrary.Topology.OrbitFiberMetric
