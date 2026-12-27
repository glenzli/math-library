import MathLibrary.Topology.RipsStages.RealMatrixIntervals
import MathLibrary.Topology.RipsStages.RealRankInversion
import MathLibrary.Topology.SimplicialNormalization.PersistenceRanks

/-!
# Equality of the actual real Rips barcode multiplicities
-/

open CategoryTheory
open scoped Classical

namespace MathLibrary.Topology.RipsStages

open SimplicialNormalization Persistence.BoundaryIntervals

universe u

variable {V W : Type u} [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W]
variable {d : V → V → ℝ} {e : W → W → ℝ} {F : Type u} [Field F]

/-- The interval count of an actual Rips reduction equals the rank of the structure map.

Math Workspace anchor: h-b3df4d068aba9966 -/
theorem ripsInterval_rank (output : (ripsFilteredBoundary d F).Reduction) (k : ℕ)
    {r s : ℝ} (h : r ≤ s) :
    (realRankCount (intervalBirth output k) (intervalDeath output k) r s : ℤ) =
      persistenceRank (ripsHomology d F k) (homOfLE h) := by
  rw [persistenceRank_of_iso (ripsIntervalDecomposition output k)]
  change (realRankCount (intervalBirth output k) (intervalDeath output k) r s : ℤ) =
    (Module.finrank F (realTransition (F := F) (intervalBirth output k) (intervalDeath output k) r s).range : ℤ)
  rw [realTransition_finrank _ _ r s h]

/-- Any natural isomorphism of actual ordinary Rips persistence diagrams preserves all real
endpoint multiplicities for every valid choice of column reductions.

Math Workspace anchor: h-b3df4d068aba9966 -/
theorem ripsInterval_multiplicities_of_iso (k : ℕ)
    (iso : ripsHomology d F k ≅ ripsHomology e F k)
    (left : (ripsFilteredBoundary d F).Reduction) (right : (ripsFilteredBoundary e F).Reduction) :
    (∀ b f : ℝ, realFiniteMultiplicity (intervalBirth left k) (intervalDeath left k) b f =
      realFiniteMultiplicity (intervalBirth right k) (intervalDeath right k) b f) ∧
    (∀ b : ℝ, realInfiniteMultiplicity (intervalBirth left k) (intervalDeath left k) b =
      realInfiniteMultiplicity (intervalBirth right k) (intervalDeath right k) b) := by
  apply real_rank_determines_multiplicities
  intro r s hrs
  exact Int.ofNat_inj.mp ((ripsInterval_rank left k hrs).trans
    ((persistenceRank_of_iso iso (homOfLE hrs)).trans (ripsInterval_rank right k hrs).symm))

/-- A surjective pullback preserves the actual barcode in ordinary homology. No interval model
or rank table is assumed. This applies to either projection of a finite correspondence.

Math Workspace anchor: h-b3df4d068aba9966 -/
theorem pullback_rips_interval_multiplicities (e : W → W → ℝ) {p : V → W}
    (surj : Function.Surjective p) (k : ℕ)
    (left : (ripsFilteredBoundary (Rips.pullback e p) F).Reduction)
    (right : (ripsFilteredBoundary e F).Reduction) :
    (∀ b f : ℝ, realFiniteMultiplicity (intervalBirth left k) (intervalDeath left k) b f =
      realFiniteMultiplicity (intervalBirth right k) (intervalDeath right k) b f) ∧
    (∀ b : ℝ, realInfiniteMultiplicity (intervalBirth left k) (intervalDeath left k) b =
      realInfiniteMultiplicity (intervalBirth right k) (intervalDeath right k) b) :=
  ripsInterval_multiplicities_of_iso k (surjective_rips_homology_iso e surj F k) left right

end MathLibrary.Topology.RipsStages
