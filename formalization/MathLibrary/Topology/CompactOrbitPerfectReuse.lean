import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Mathlib reuse: the orbit quotient of a compact group is open and perfect

The standard open and closed orbit quotient theorems give the two mapping
properties; compact fibers follow directly from the continuous orbit map
on the compact group. Anonymous examples verify the exact textbook
conjunction without duplicating those standard results.
-/

open Set Topology

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [IsTopologicalGroup G] [ContinuousSMul G X] [CompactSpace G]

example (F : Set X) :
    (Quotient.mk (MulAction.orbitRel G X)) ⁻¹'
      ((Quotient.mk (MulAction.orbitRel G X)) '' F) = ⋃ g : G, (g • ·) '' F :=
  MulAction.quotient_preimage_image_eq_union_mul F

example (x : X) :
    (Quotient.mk (MulAction.orbitRel G X)) ⁻¹'
      {Quotient.mk (MulAction.orbitRel G X) x} = range (fun g : G => g • x) := by
  ext y
  change (Quotient.mk (MulAction.orbitRel G X) y =
    Quotient.mk (MulAction.orbitRel G X) x) ↔ y ∈ range (fun g : G => g • x)
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff, mem_range]

example :
    let q := Quotient.mk (MulAction.orbitRel G X)
    Continuous q ∧ IsOpenMap q ∧ IsClosedMap q ∧
      Function.Surjective q ∧ (∀ y, IsCompact (q ⁻¹' {y})) := by
  dsimp
  refine ⟨continuous_quot_mk, isOpenMap_quotient_mk'_mul,
    MulAction.isClosedMap_quotient, Quotient.mk_surjective, ?_⟩
  intro y
  induction y using Quotient.inductionOn with
  | _ x =>
    have he : (Quotient.mk (MulAction.orbitRel G X)) ⁻¹'
        {Quotient.mk (MulAction.orbitRel G X) x} = range (fun g : G => g • x) := by
      ext z
      change (Quotient.mk (MulAction.orbitRel G X) z =
        Quotient.mk (MulAction.orbitRel G X) x) ↔ z ∈ range (fun g : G => g • x)
      rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff, mem_range]
    rw [he]
    exact isCompact_range (continuous_id.smul continuous_const)

example (F : Set X) (hF : IsClosed F) :
    IsClosed ((Quotient.mk (MulAction.orbitRel G X)) '' F) :=
  MulAction.isClosedMap_quotient F hF
