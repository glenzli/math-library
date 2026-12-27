import MathLibrary.Topology.PersistenceStability.ThreePointLineExample
import MathLibrary.Topology.PersistenceStability.ThreePointLineClouds

/-!
# The three-point line exercise with the actual clouds in ℝ
-/

namespace MathLibrary.Topology.Persistence.Stability

open PersistenceStability RipsStages

noncomputable section

local instance : Nonempty ↥(threePointLineCloud : Set ℝ) :=
  Finset.nonempty_coe_sort.mpr threePointLineCloud_nonempty

local instance : Nonempty ↥(twoPointEndpointsCloud : Set ℝ) :=
  Finset.nonempty_coe_sort.mpr twoPointEndpointsCloud_nonempty

private theorem line_distance_entries (i j : Fin 3) :
    dist (threePointLineCloudEquiv i) (threePointLineCloudEquiv j) =
      |(i.val : ℝ) - (j.val : ℝ)| :=
  congrFun (congrFun threePointLineCloud_pullback_dist i) j

private theorem endpoints_distance_entries (i j : Fin 2) :
    dist (twoPointEndpointsCloudEquiv i) (twoPointEndpointsCloudEquiv j) =
      if i = j then 0 else 2 :=
  congrFun (congrFun twoPointEndpointsCloud_pullback_dist i) j

/-- The literal correspondence identified by the fold has distortion exactly one,
and every correspondence has at least that distortion.

Math Workspace anchor: h-09a075916603b7f2 -/
theorem line_cloud_correspondence_cost :
    (Rips.Correspondence.lineFoldCorrespondence threePointLineCloudEquiv twoPointEndpointsCloudEquiv).distortion = 1 ∧
      ∀ R : Rips.Correspondence (threePointLineCloud : Set ℝ) (twoPointEndpointsCloud : Set ℝ),
        1 ≤ R.distortion :=
  ⟨Rips.Correspondence.line_fold_distortion_eq_one threePointLineCloudEquiv twoPointEndpointsCloudEquiv
      line_distance_entries endpoints_distance_entries,
    fun R => Rips.Correspondence.line_to_endpoints_distortion_lower threePointLineCloudEquiv twoPointEndpointsCloudEquiv
      line_distance_entries R⟩

/-- The finite GH distance of the two actual point clouds is one half.

Math Workspace anchor: h-09a075916603b7f2 -/
theorem line_cloud_finiteGH :
    Rips.Correspondence.finiteGH (X := ↥(threePointLineCloud : Set ℝ))
      (Y := ↥(twoPointEndpointsCloud : Set ℝ)) = 1 / 2 :=
  Rips.Correspondence.line_endpoints_finiteGH_eq_half threePointLineCloudEquiv twoPointEndpointsCloudEquiv
    line_distance_entries endpoints_distance_entries

/-- In ordinary H0 the actual bottleneck distance is one, equal to twice the finite GH
distance of the displayed subsets of ℝ.

Math Workspace anchor: h-09a075916603b7f2 -/
theorem line_cloud_rips_sharp {F : Type} [Field F]
    (left : (ripsFilteredBoundary
      (dist : ↥(threePointLineCloud : Set ℝ) → ↥(threePointLineCloud : Set ℝ) → ℝ) F).Reduction)
    (right : (ripsFilteredBoundary
      (dist : ↥(twoPointEndpointsCloud : Set ℝ) → ↥(twoPointEndpointsCloud : Set ℝ) → ℝ) F).Reduction) :
    bottleneck (rips_barcode left 0) (rips_barcode right 0) = 1 ∧
      bottleneck (rips_barcode left 0) (rips_barcode right 0) =
        ((2 * Rips.Correspondence.finiteGH (X := ↥(threePointLineCloud : Set ℝ))
          (Y := ↥(twoPointEndpointsCloud : Set ℝ)) : ℝ) : WithTop ℝ) := by
  have metric := three_point_line_rips_bottleneck threePointLineCloudEquiv twoPointEndpointsCloudEquiv
    threePointLineCloud_pullback_dist twoPointEndpointsCloud_pullback_dist left right
  refine ⟨by simpa only [WithTop.coe_one] using metric, ?_⟩
  rw [metric, line_cloud_finiteGH]
  norm_num

end

end MathLibrary.Topology.Persistence.Stability
