import MathLibrary.Topology.PersistenceStability.SquareRipsBarcode
import MathLibrary.Topology.PersistenceStability.TwoPointStabilityExamples

/-!
# The Rips bottleneck calculation for the two Euclidean squares
-/

namespace MathLibrary.Topology.Persistence.Stability

open PersistenceStability RipsStages

noncomputable section

local instance squareVertices_fintype (c : ℝ) : Fintype (SquareVertices c) :=
  Fintype.ofFinite _

private theorem squareDistance_pullback (c : ℝ) (hc : 0 < c) :
    Rips.pullback (dist : SquareVertices c → SquareVertices c → ℝ) (squareVertexEquiv c hc) = squareDist c := by
  funext i j
  exact dist_squareVertex_eq_squareDist c hc i j

/-- The geometric square and its cyclic coordinate model have the same single H1 bar.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem geometric_square_h1_matching (c : ℝ) (hc : 0 < c) [LinearOrder (SquareVertices c)]
    {F : Type} [Field F]
    (output : (ripsFilteredBoundary (dist : SquareVertices c → SquareVertices c → ℝ) F).Reduction) :
    HasMatching (rips_barcode output 1) (square_interval_barcode c hc) 0 := by
  let e := squareVertexEquiv c hc
  let model := (ripsFilteredBoundary (Rips.pullback (dist : SquareVertices c → SquareVertices c → ℝ) e) F).chooseReduction
  have project := pullback_rips_barcode_matching_zero (dist : SquareVertices c → SquareVertices c → ℝ)
    e.surjective 1 model output
  have transport : ∀ g : Fin 4 → Fin 4 → ℝ, g = squareDist c →
      ∀ o : (ripsFilteredBoundary g F).Reduction,
        HasMatching (rips_barcode o 1) (square_interval_barcode c hc) 0 := by
    intro g eq o
    subst g
    exact square_rips_h1_barcode_matching_zero F c hc o
  simpa only [zero_add] using project.symm.trans (transport _ (squareDistance_pullback c hc) model)

/-- For the two literal Euclidean squares, every pair of legal reductions gives the
stated ordinary H1 barcodes, exact bottleneck distance and correspondence upper bound.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem geometric_square_rips_exercise
    [LinearOrder (SquareVertices 1)] [LinearOrder (SquareVertices (11 / 10))] {F : Type} [Field F]
    (left : (ripsFilteredBoundary (dist : SquareVertices 1 → SquareVertices 1 → ℝ) F).Reduction)
    (right : (ripsFilteredBoundary (dist : SquareVertices (11 / 10) → SquareVertices (11 / 10) → ℝ)
      F).Reduction) :
    HasMatching (rips_barcode left 1) (square_interval_barcode 1 (by norm_num)) 0 ∧
    HasMatching (rips_barcode right 1) (square_interval_barcode (11 / 10) (by norm_num)) 0 ∧
    bottleneck (rips_barcode left 1) (rips_barcode right 1) = ((Real.sqrt 2 / 10 : ℝ) : WithTop ℝ) ∧
    bottleneck (rips_barcode left 1) (rips_barcode right 1) ≤
      ((squarePositionCorrespondence 1 (11 / 10)).distortion : WithTop ℝ) ∧
    (squarePositionCorrespondence 1 (11 / 10)).distortion = Real.sqrt 2 / 10 := by
  have first := geometric_square_h1_matching 1 (by norm_num) left
  have second := geometric_square_h1_matching (11 / 10) (by norm_num) right
  refine ⟨first, second, ?_, ?_, squarePositionCorrespondence_unit_scaled_distortion⟩
  · rw [bottleneck_eq_of_zero_matching first second]
    exact square_interval_bottleneck
  · exact correspondence_rips_bottleneck_le (squarePositionCorrespondence 1 (11 / 10)) 1 left right

end

end MathLibrary.Topology.Persistence.Stability
