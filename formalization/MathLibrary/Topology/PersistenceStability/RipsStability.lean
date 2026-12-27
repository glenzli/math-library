import MathLibrary.Topology.PersistenceStability.RipsFixedBoundary
import MathLibrary.Topology.PersistenceStability.FixedComplexStability
import MathLibrary.Topology.PersistenceStability.RipsGradePerturbation
import MathLibrary.Topology.PersistenceStability.FiniteCorrespondenceDistance
import MathLibrary.Topology.RipsStages.ProjectionBarcodes

/-!
# Finite Rips bottleneck stability for actual persistence barcodes
-/

open scoped Classical

namespace MathLibrary.Topology.Persistence.Stability

open PersistenceStability RipsStages

universe u

variable {F : Type u} [Field F]

/-- The nonempty interval labels of a surjective pullback and its base can be
matched at zero cost, for arbitrary legal reductions.

Math Workspace anchor: h-bb3ad69c1d2cc6dd -/
theorem pullback_rips_barcode_matching_zero {V W : Type u}
    [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
    (d : W → W → ℝ) {p : V → W} (surjective : Function.Surjective p) (k : ℕ)
    (left : (ripsFilteredBoundary (Rips.pullback d p) F).Reduction)
    (right : (ripsFilteredBoundary d F).Reduction) :
    HasMatching (rips_barcode left k) (rips_barcode right k) 0 := by
  obtain ⟨finite, infinite⟩ := pullback_rips_interval_multiplicities d surjective k left right
  exact zero_budget_of_equal_multiplicities (intervalBirth left k) (intervalDeath left k)
    (intervalBirth right k) (intervalDeath right k) finite infinite

variable {X Y : Type u} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable [Fintype X] [LinearOrder X] [Fintype Y] [LinearOrder Y] [Nonempty X] [Nonempty Y]

omit [Nonempty Y] in
/-- The distortion of any correspondence bounds the matching budget of the original
ordinary Rips barcodes. The two reductions may be chosen independently.

Math Workspace anchor: h-bb3ad69c1d2cc6dd -/
theorem correspondence_rips_barcode_matching (R : Rips.Correspondence X Y) (k : ℕ)
    (left : (ripsFilteredBoundary (dist : X → X → ℝ) F).Reduction)
    (right : (ripsFilteredBoundary (dist : Y → Y → ℝ) F).Reduction) :
    HasMatching (rips_barcode left k) (rips_barcode right k) R.distortion := by
  letI : Fintype R.points := Fintype.ofFinite _
  letI : LinearOrder R.points := LinearOrder.lift' (Fintype.equivFin R.points) (Fintype.equivFin R.points).injective
  let first := (ripsFilteredBoundary R.fst_dist F).chooseReduction
  let second := (ripsFilteredBoundary R.snd_dist F).chooseReduction
  have left_projection := pullback_rips_barcode_matching_zero (dist : X → X → ℝ) R.fst_surjective k first left
  have right_projection := pullback_rips_barcode_matching_zero (dist : Y → Y → ℝ) R.snd_surjective k second right
  have left_matrix := rips_barcode_hasMatching_zero R.fst_dist F first k
  have right_matrix := rips_barcode_hasMatching_zero R.snd_dist F second k
  have common := (rips_fixed_boundary R.points F).stability_matching
    (FaceLabel.threshold R.fst_dist) (FaceLabel.threshold R.snd_dist)
    (rips_threshold_admissible R.fst_dist F) (rips_threshold_admissible R.snd_dist F)
    k R.distortion_nonneg (correspondence_face_grade_bound R)
  simpa only [zero_add, add_zero] using
    (((left_projection.symm.trans left_matrix).trans common).trans right_matrix.symm).trans right_projection

omit [Nonempty Y] in
/-- The actual bottleneck minimum is at most the distortion of any correspondence.

Math Workspace anchor: h-bb3ad69c1d2cc6dd -/
theorem correspondence_rips_bottleneck_le (R : Rips.Correspondence X Y) (k : ℕ)
    (left : (ripsFilteredBoundary (dist : X → X → ℝ) F).Reduction)
    (right : (ripsFilteredBoundary (dist : Y → Y → ℝ) F).Reduction) :
    bottleneck (rips_barcode left k) (rips_barcode right k) ≤ (R.distortion : WithTop ℝ) :=
  (bottleneck_le_iff _ _ _).mpr (correspondence_rips_barcode_matching R k left right)

/-- Minimizing distortion gives the factor-two bound for the finite correspondence
Gromov--Hausdorff distance used in the textbook.

Math Workspace anchor: h-bb3ad69c1d2cc6dd -/
theorem finite_rips_bottleneck_le_twice_gh (k : ℕ)
    (left : (ripsFilteredBoundary (dist : X → X → ℝ) F).Reduction)
    (right : (ripsFilteredBoundary (dist : Y → Y → ℝ) F).Reduction) :
    bottleneck (rips_barcode left k) (rips_barcode right k) ≤
      ((2 * Rips.Correspondence.finiteGH (X := X) (Y := Y) : ℝ) : WithTop ℝ) := by
  obtain ⟨R, minimum⟩ := Rips.Correspondence.distortion_of_minimizer (X := X) (Y := Y)
  exact minimum ▸ correspondence_rips_bottleneck_le R k left right

end MathLibrary.Topology.Persistence.Stability
