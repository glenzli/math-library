import MathLibrary.Topology.PersistenceStability.CoordinatePermutations
import MathLibrary.Topology.PersistenceStability.BudgetConstruction
import MathLibrary.Topology.SimplicialNormalization.PersistenceRanks

/-!
# Matching common reductions and comparing equal filtrations in different orders
-/

open CategoryTheory
open scoped Classical

namespace MathLibrary.Topology.Persistence.Stability

open BoundaryIntervals RipsStages PersistenceStability SimplicialNormalization

universe u

variable {F : Type*} [Field F] {n : ℕ} {C D : FilteredBoundary F n}

noncomputable section

instance {ι : Type u} [Finite ι] (birth : ι → ℝ) (death : ι → WithTop ℝ) :
    Fintype (NonemptyLabels birth death) := by
  unfold NonemptyLabels
  exact Fintype.ofFinite _

/-- The nonempty intervals read from the chosen reduction at the stated grades. -/
abbrev realBarcode (output : C.Reduction) (f : Fin n → ℝ) (k : ℕ) :
    NonemptyLabels (realBirth output f k) (realDeath output f k) → Interval :=
  intervalAt

/-- Read the same reduction at two grade assignments. The partial matching uses the
common zero-column labels; a label empty on one side incurs only a diagonal cost.

Math Workspace anchor: h-68d75661e2e39544 -/
theorem common_order_hasMatching (output : C.Reduction) (f g : Fin n → ℝ) (k : ℕ)
    {ε : ℝ} (nonnegative : 0 ≤ ε) (bound : ∀ i, |f i - g i| ≤ ε) :
    HasMatching (realBarcode output f k) (realBarcode output g k) ε := by
  refine ⟨PartialMatching.onLabels _ _, onLabels_withinBudget_of_endpoint_changes _ _ _ _
    nonnegative (fun i => bound i.val) ?_⟩
  intro i
  by_cases paired : ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val
  · right
    let j := Classical.choose paired
    exact ⟨f j, g j, by simp only [realDeath, dif_pos paired, j], by simp only [realDeath, dif_pos paired, j], bound j⟩
  · left
    simp [realDeath, paired]

private theorem interval_map_rank {ι : Type*} [Fintype ι] (F : Type*) [Field F]
    (birth : ι → ℝ) (death : ι → WithTop ℝ) {r s : ℝ} (hrs : r ≤ s) :
    persistenceRank (realIntervalDiagram F birth death) (homOfLE hrs) =
      (realRankCount birth death r s : ℤ) := by
  change (Module.finrank F (realTransition (F := F) birth death r s).range : ℤ) = _
  rw [realTransition_finrank birth death r s hrs]

/-- A natural isomorphism between real interval diagrams gives a zero-budget matching
on their actual nonempty interval labels.

Math Workspace anchor: h-68d75661e2e39544 -/
theorem intervalIso_hasMatching_zero {ι κ : Type u} [Fintype ι] [Fintype κ]
    (F : Type*) [Field F] {b : ι → ℝ} {d : ι → WithTop ℝ} {b' : κ → ℝ} {d' : κ → WithTop ℝ}
    (iso : realIntervalDiagram F b d ≅ realIntervalDiagram F b' d') :
    HasMatching (intervalAt (birth := b) (death := d)) (intervalAt (birth := b') (death := d')) 0 := by
  have ranks : ∀ r s : ℝ, r ≤ s → realRankCount b d r s = realRankCount b' d' r s := by
    intro r s h
    exact Int.ofNat_inj.mp ((interval_map_rank F b d h).symm.trans
      ((persistenceRank_of_iso iso (homOfLE h)).trans (interval_map_rank F b' d' h)))
  obtain ⟨finite, infinite⟩ := real_rank_determines_multiplicities b d b' d' ranks
  exact zero_budget_of_equal_multiplicities b d b' d' finite infinite

/-- A re-enumeration at the same real grades allows the two computed barcodes to be
identified at zero cost, with both reductions chosen arbitrarily.

Math Workspace anchor: h-68d75661e2e39544 -/
theorem CoordinateChange.reduction_hasMatching_zero {f g : Fin n → ℝ}
    (changeOrder : CoordinateChange C D f g) (hf : Monotone f) (hg : Monotone g)
    (left : C.Reduction) (right : D.Reduction) (k : ℕ) :
    HasMatching (realBarcode left f k) (realBarcode right g k) 0 :=
  intervalIso_hasMatching_zero F ((realFilteredBarcodeIso left f hf k).symm ≪≫
    changeOrder.homologyIso hf hg k ≪≫ realFilteredBarcodeIso right g hg k)

end

end MathLibrary.Topology.Persistence.Stability
