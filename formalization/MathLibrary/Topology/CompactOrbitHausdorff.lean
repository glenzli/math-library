import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Hausdorff orbit spaces for compact groups

The standard proper-action theorem already supplies Hausdorff quotients.
Compactness supplies the missing properness bridge using the actual
ultrafilter characterization, without requiring Hausdorffness of the group.
-/

open Set Filter Topology

namespace MathLibrary.Topology.CompactOrbitHausdorff

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [CompactSpace G] [T2Space X]

/-- A continuous action of a compact group on a Hausdorff space is proper. -/
theorem compact_group_proper_action : ProperSMul G X := by
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  refine ⟨inferInstance, ?_⟩
  intro U x y h
  exact ⟨(U.map Prod.fst).lim, (U.map Prod.fst).le_nhds_lim⟩

/-- The genuine orbit quotient is Hausdorff.
Math Workspace anchor: h-216f5739669c6deb
-/
theorem compact_group_orbit_t2 : T2Space (Quotient (MulAction.orbitRel G X)) := by
  letI : ProperSMul G X := compact_group_proper_action
  exact t2Space_quotient_mulAction_of_properSMul

end MathLibrary.Topology.CompactOrbitHausdorff
