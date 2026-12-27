import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Mathlib reuse: the compact-hyperspace union map is 1-Lipschitz

The standard NonemptyCompacts type already has the Hausdorff metric,
and its sup operation is actual union. The existing lipschitz_sup is
the theorem in the textbook, with a stronger ambient-space generality.
-/

open Set Topology TopologicalSpace Metric
variable {X : Type*} [MetricSpace X]

-- The exact bundled union operation is already 1-Lipschitz.
example : LipschitzWith 1
    (fun p : NonemptyCompacts X × NonemptyCompacts X => p.1 ⊔ p.2) :=
  NonemptyCompacts.lipschitz_sup

-- The actual real Hausdorff-distance inequality, with the maximum product metric.
example (A B C D : NonemptyCompacts X) :
    hausdorffDist ((A : Set X) ∪ B) ((C : Set X) ∪ D) ≤
      max (hausdorffDist (A : Set X) C) (hausdorffDist (B : Set X) D) := by
  have h := (NonemptyCompacts.lipschitz_sup (α := X)).dist_le_mul (A, B) (C, D)
  simpa only [NNReal.coe_one, one_mul, Prod.dist_eq, NonemptyCompacts.dist_eq,
    NonemptyCompacts.coe_sup] using h

-- Continuity of precisely the nonempty compact union operation.
example : Continuous
    (fun p : NonemptyCompacts X × NonemptyCompacts X => p.1 ⊔ p.2) :=
  NonemptyCompacts.lipschitz_sup.continuous

-- The operation is union of underlying sets, not a different bundled operation.
example (A B : NonemptyCompacts X) :
    ((A ⊔ B : NonemptyCompacts X) : Set X) = (A : Set X) ∪ B :=
  NonemptyCompacts.coe_sup A B
