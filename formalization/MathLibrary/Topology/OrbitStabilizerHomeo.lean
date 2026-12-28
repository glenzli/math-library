import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Orbit-stabilizer homeomorphism for a compact group action

Mathlib supplies the algebraic orbit-stabilizer equivalence. Here the same
equivalence is a homeomorphism for the actual quotient and subtype
topologies, using compactness and Hausdorffness.
-/

open Set Topology

namespace MathLibrary.Topology.OrbitStabilizerHomeo

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- Each point stabilizer is closed, without needing compactness.
Math Workspace anchor: h-240468b05d619393
-/
theorem stabilizer_closed (x : X) : IsClosed (MulAction.stabilizer G x : Set G) := by
  change IsClosed ((fun g : G => g • x) ⁻¹' {x})
  exact isClosed_singleton.preimage (continuous_id.smul continuous_const)

variable [CompactSpace G]

/-- Actual homeomorphism from the coset quotient to the orbit subspace.
Math Workspace anchor: h-240468b05d619393
-/
noncomputable def orbit_stabilizer_homeomorph (x : X) :
    (G ⧸ MulAction.stabilizer G x) ≃ₜ MulAction.orbit G x := by
  let e := (MulAction.orbitEquivQuotientStabilizer G x).symm
  have hc : Continuous e := by
    rw [(QuotientGroup.isQuotientMap_mk (MulAction.stabilizer G x)).continuous_iff]
    exact (continuous_id.smul continuous_const).subtype_mk _
  exact e.toHomeomorphOfContinuousClosed hc hc.isClosedMap

/-- The homeomorphism has exactly the textbook map on coset representatives.
Math Workspace anchor: h-240468b05d619393
-/
theorem orbit_stabilizer_homeomorph_apply (x : X) (g : G) :
    ((orbit_stabilizer_homeomorph (G := G) x) (QuotientGroup.mk g) : X) = g • x :=
  MulAction.orbitEquivQuotientStabilizer_symm_apply G x g

end MathLibrary.Topology.OrbitStabilizerHomeo
