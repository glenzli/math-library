import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Data.Finite.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite nonempty subsets of a metric space as a Hausdorff hyperspace
-/

open Set TopologicalSpace Metric

namespace MathLibrary.Topology.FiniteHyperspace

variable {X : Type*} [MetricSpace X]

/-- The family of nonempty compact sets of at most k points. Explicit finiteness
excludes infinite sets, whose `Nat.card` is zero by convention. -/
def finiteFamily (k : ℕ) : Set (NonemptyCompacts X) :=
  {K | (K : Set X).Finite ∧ Nat.card (K : Set X) ≤ k}

/-- The coordinate parametrization, whose range is the set of distinct entries
of a nonempty tuple. Repeated entries are allowed. -/
def tupleCompact {k : ℕ} [NeZero k] (x : Fin k → X) : NonemptyCompacts X := by
  letI : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne k))
  exact ⟨⟨range x, (finite_range x).isCompact⟩, range_nonempty x⟩

/-- Math Workspace anchor: h-9b370336ed753984
In the maximum metric on the finite tuple space and Hausdorff metric on the
hyperspace, the coordinate parametrization is 1-Lipschitz. -/
theorem lipschitz_tupleCompact (k : ℕ) [NeZero k] :
    LipschitzWith 1 (tupleCompact (X := X) (k := k)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, NonemptyCompacts.dist_eq]
  change hausdorffDist (range x) (range y) ≤ dist x y
  apply hausdorffDist_le_of_mem_dist dist_nonneg
  · rintro a ⟨i, rfl⟩
    exact ⟨y i, ⟨i, rfl⟩, dist_le_pi_dist x y i⟩
  · rintro b ⟨i, rfl⟩
    exact ⟨x i, ⟨i, rfl⟩, (dist_le_pi_dist y x i).trans_eq (dist_comm y x)⟩

/-- Math Workspace anchor: h-9b370336ed753984
The coordinate map parametrizes the entire family: each finite nonempty set of
at most k points is represented, and no other compact set is represented. -/
theorem range_tupleCompact (k : ℕ) [NeZero k] :
    range (tupleCompact (X := X) (k := k)) = finiteFamily (X := X) k := by
  classical
  ext K
  constructor
  · rintro ⟨x, rfl⟩
    change (range x).Finite ∧ Nat.card (range x) ≤ k
    exact ⟨finite_range x, (Nat.card_le_card_of_surjective _ rangeFactorization_surjective).trans_eq
      (Nat.card_fin k)⟩
  · rintro ⟨hf, hk⟩
    letI : Finite (K : Set X) := hf.to_subtype
    letI : Nonempty (K : Set X) := K.nonempty.to_subtype
    let e : (K : Set X) ≃ Fin (Nat.card (K : Set X)) := Finite.equivFin _
    let f : ↥(K : Set X) → Fin k := Fin.castLE hk ∘ e
    have hInjective : Function.Injective f := (Fin.castLE_injective hk).comp e.injective
    obtain ⟨g, hg⟩ := hInjective.hasLeftInverse
    let x : Fin k → X := fun i => (g i : X)
    refine ⟨x, NonemptyCompacts.ext ?_⟩
    change range x = (K : Set X)
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (g i).property
    · intro ha
      obtain ⟨i, hi⟩ := hg.surjective ⟨a, ha⟩
      exact ⟨i, congrArg Subtype.val hi⟩

/-- Math Workspace anchor: h-9b370336ed753984
For compact X the family is compact in the Hausdorff hyperspace. -/
theorem isCompact_finiteFamily [CompactSpace X] (k : ℕ) [NeZero k] :
    IsCompact (finiteFamily (X := X) k) := by
  rw [← range_tupleCompact]
  exact isCompact_range (lipschitz_tupleCompact k).continuous

/-- Math Workspace anchor: h-9b370336ed753984
For connected X the family is connected. -/
theorem isConnected_finiteFamily [ConnectedSpace X] (k : ℕ) [NeZero k] :
    IsConnected (finiteFamily (X := X) k) := by
  rw [← range_tupleCompact]
  exact isConnected_range (lipschitz_tupleCompact k).continuous

/-- Math Workspace anchor: h-9b370336ed753984
For path-connected X the family is path-connected. -/
theorem isPathConnected_finiteFamily [PathConnectedSpace X] (k : ℕ) [NeZero k] :
    IsPathConnected (finiteFamily (X := X) k) := by
  letI : PathConnectedSpace (Fin k → X) :=
    { nonempty := by
        obtain ⟨x⟩ := (PathConnectedSpace.nonempty : Nonempty X)
        exact ⟨fun _ => x⟩
      joined := fun x y => ⟨Path.pi fun i => PathConnectedSpace.somePath (x i) (y i)⟩ }
  rw [← range_tupleCompact]
  exact isPathConnected_range (lipschitz_tupleCompact k).continuous

end MathLibrary.Topology.FiniteHyperspace
