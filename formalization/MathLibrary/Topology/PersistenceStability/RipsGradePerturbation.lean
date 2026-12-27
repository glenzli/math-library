import MathLibrary.Topology.RipsStages.FaceGrades
import MathLibrary.Topology.Rips.Correspondence
import Mathlib.Tactic.Linarith

/-!
# Distortion bounds the change of every Rips simplex grade
-/

namespace MathLibrary.Topology.Persistence.Stability

open RipsStages

variable {V : Type*} [LinearOrder V]

/-- Taking maxima over the same ordered vertex pairs preserves a uniform
absolute difference bound.

Math Workspace anchor: h-bb3ad69c1d2cc6dd -/
theorem face_threshold_abs_sub_le (d e : V → V → ℝ) (σ : FaceLabel V) {ε : ℝ}
    (bound : ∀ u v, |d u v - e u v| ≤ ε) :
    |FaceLabel.threshold d σ - FaceLabel.threshold e σ| ≤ ε := by
  have forward : FaceLabel.threshold d σ ≤ FaceLabel.threshold e σ + ε := by
    apply (FaceLabel.threshold_le_iff d σ _).mpr
    intro u hu v hv
    have original := (FaceLabel.threshold_le_iff e σ _).mp le_rfl u hu v hv
    have pair := (abs_le.mp (bound u v)).2
    linarith
  have reverse : FaceLabel.threshold e σ ≤ FaceLabel.threshold d σ + ε := by
    apply (FaceLabel.threshold_le_iff e σ _).mpr
    intro u hu v hv
    have original := (FaceLabel.threshold_le_iff d σ _).mp le_rfl u hu v hv
    have pair := (abs_le.mp (bound u v)).1
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Both Rips filters use the common faces of the finite correspondence.

Math Workspace anchor: h-bb3ad69c1d2cc6dd -/
theorem correspondence_face_grade_bound {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [Finite X] [Finite Y] [Nonempty X]
    (R : Rips.Correspondence X Y) [LinearOrder R.points] (σ : FaceLabel R.points) :
    |FaceLabel.threshold R.fst_dist σ - FaceLabel.threshold R.snd_dist σ| ≤ R.distortion :=
  face_threshold_abs_sub_le R.fst_dist R.snd_dist σ (R.abs_sub_dist_le_distortion)

end MathLibrary.Topology.Persistence.Stability
