import MathLibrary.Topology.PersistenceStability.RipsStability
import MathLibrary.Topology.PersistenceStability.ThreePointLineCorrespondence
import MathLibrary.Topology.PersistenceStability.ThreePointLineBottleneck
import MathLibrary.Topology.PersistenceStability.ThreePointPathBarcode
import MathLibrary.Topology.PersistenceStability.TwoPointStabilityExamples

/-!
# The actual bottleneck distance of the three-point line and its endpoints
-/

open scoped Classical

namespace MathLibrary.Topology.Persistence.Stability

open PersistenceStability RipsStages

private theorem threePointPathBarcode_eq_cost_model :
    threePointPathBarcode = three_point_line_barcode := by
  funext i
  fin_cases i <;> rfl

/-- With the native finite labels, the two actual ordinary zero-dimensional Rips
barcodes have bottleneck distance one. -/
theorem three_point_labeled_rips_bottleneck {F : Type} [Field F]
    (left : (ripsFilteredBoundary threePointPathDist F).Reduction)
    (right : (ripsFilteredBoundary (twoPointDist 2) F).Reduction) :
    bottleneck (rips_barcode left 0) (rips_barcode right 0) = ((1 : ℝ) : WithTop ℝ) := by
  rw [bottleneck_eq_of_zero_matching (threePoint_path_rips_barcode_matching_zero left)
      (twoPoint_rips_barcode_matching_zero 2 (by norm_num) right), threePointPathBarcode_eq_cost_model]
  exact three_point_line_bottleneck

private theorem enumerated_cloud_matches {ι V indices : Type}
    [Fintype ι] [LinearOrder ι] [Fintype V] [LinearOrder V] [PseudoMetricSpace V] {F : Type} [Field F]
    (e : ι ≃ V) (d : ι → ι → ℝ) (actual : Rips.pullback (dist : V → V → ℝ) e = d)
    (bars : indices → Interval)
    (computed : ∀ o : (ripsFilteredBoundary d F).Reduction, HasMatching (rips_barcode o 0) bars 0)
    (output : (ripsFilteredBoundary (dist : V → V → ℝ) F).Reduction) :
    HasMatching (rips_barcode output 0) bars 0 := by
  let model := (ripsFilteredBoundary (Rips.pullback (dist : V → V → ℝ) e) F).chooseReduction
  have projection := pullback_rips_barcode_matching_zero (dist : V → V → ℝ) e.surjective 0 model output
  have transport : ∀ (g : ι → ι → ℝ), g = d → ∀ o : (ripsFilteredBoundary g F).Reduction,
      HasMatching (rips_barcode o 0) bars 0 := by
    intro g eq o
    subst g
    exact computed o
  simpa only [zero_add] using projection.symm.trans (transport _ actual model)

/-- Chapter 21 exercise 4 for arbitrary enumerations of the two clouds in the exercise.

Math Workspace anchor: h-09a075916603b7f2 -/
theorem three_point_line_rips_bottleneck {X Y F : Type} [Field F] [LinearOrder X] [LinearOrder Y]
    [Fintype X] [Fintype Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : Fin 3 ≃ X) (f : Fin 2 ≃ Y)
    (path_metric : Rips.pullback (dist : X → X → ℝ) e = threePointPathDist)
    (endpoint_metric : Rips.pullback (dist : Y → Y → ℝ) f = twoPointDist 2)
    (left : (ripsFilteredBoundary (dist : X → X → ℝ) F).Reduction)
    (right : (ripsFilteredBoundary (dist : Y → Y → ℝ) F).Reduction) :
    bottleneck (rips_barcode left 0) (rips_barcode right 0) = ((1 : ℝ) : WithTop ℝ) := by
  have hm := enumerated_cloud_matches e threePointPathDist path_metric threePointPathBarcode
    threePoint_path_rips_barcode_matching_zero left
  have hn := enumerated_cloud_matches f (twoPointDist 2) endpoint_metric (twoPointBarcode 2 (by norm_num))
    (twoPoint_rips_barcode_matching_zero 2 (by norm_num)) right
  rw [bottleneck_eq_of_zero_matching hm hn, threePointPathBarcode_eq_cost_model]
  exact three_point_line_bottleneck

end MathLibrary.Topology.Persistence.Stability
