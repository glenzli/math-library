import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Mathlib reuse: orbit quotient openness for an arbitrary group action

Every fixed group element acts continuously, and its inverse also acts
continuously. No topology or compactness of the group is needed for the
openness argument. The existing Mathlib declarations provide the exact
textbook result; these anonymous examples test its mathematical meaning.
-/

open Set Topology

variable {G X : Type*} [Group G] [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

example :
    IsOpenMap (Quotient.mk (MulAction.orbitRel G X)) :=
  isOpenMap_quotient_mk'_mul

example :
    IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X)) :=
  MulAction.isOpenQuotientMap_quotientMk

example (U : Set X) :
    (Quotient.mk (MulAction.orbitRel G X)) ⁻¹'
      ((Quotient.mk (MulAction.orbitRel G X)) '' U) = ⋃ g : G, (g • ·) '' U :=
  MulAction.quotient_preimage_image_eq_union_mul U

example (U : Set X) (hU : IsOpen U) :
    IsOpen ((Quotient.mk (MulAction.orbitRel G X)) '' U) :=
  isOpenMap_quotient_mk'_mul U hU
