import MathLibrary.GeometricMeasureTheory.HemisphereArea.ClosedHemisphereGeometry
import MathLibrary.GeometricMeasureTheory.HemisphereArea.EuclideanRadialIntegral
import MathLibrary.GeometricMeasureTheory.HemisphereArea.HemisphereRadialIntegral

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Metric Set
open scoped ENNReal Gradient

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The radial seam within the actual equatorial disk, including its center.

Math Workspace anchor: h-457ba871783f57ca
-/
def hemispherePolarSeam (R : ℝ) : Set Plane :=
  ball 0 R ∩ {x | 0 ≤ x 0 ∧ x 1 = 0}

/-- Math Workspace anchor: h-457ba871783f57ca
-/
theorem hemispherePolarSeam_volume (R : ℝ) : volume (hemispherePolarSeam R) = 0 := by
  let P : Set (Fin 2 → ℝ) := {p | p 1 = 0}
  have hP : MeasurableSet P :=
    (isClosed_eq (continuous_apply (1 : Fin 2)) continuous_const).measurableSet
  apply measure_mono_null (t := WithLp.ofLp ⁻¹' P) (fun _ hx => hx.2.2)
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hP.nullMeasurableSet, volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) 1 0

/-- The graph above the removed planar ray and origin has zero area.

Math Workspace anchor: h-61377aa154e198ca
-/
theorem hemispherePolarSeam_graph_area (R : ℝ) :
    normalizedHausdorffMeasure 2 (scalarEuclideanGraph (hemisphereHeight R) '' hemispherePolarSeam R) =
      0 := by
  have hCont (i : Fin 2) : Continuous (fun x : Plane => x i) :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  have hm : MeasurableSet (hemispherePolarSeam R) :=
    measurableSet_ball.inter
      (((isClosed_le continuous_const (hCont 0)).inter
        (isClosed_eq (hCont 1) continuous_const)).measurableSet)
  rw [(smoothScalarGraph_area isOpen_ball hm inter_subset_left (hemisphereHeight_contDiffOn R)).2,
    Measure.restrict_eq_zero.mpr (hemispherePolarSeam_volume R), lintegral_zero_measure]

/-- The true graph over the open disk has normalized area 2πR².

Math Workspace anchor: h-61377aa154e198ca
-/
theorem hemisphereOpenGraph_area {R : ℝ} (hR : 0 < R) :
    normalizedHausdorffMeasure 2
      (scalarEuclideanGraph (hemisphereHeight R) '' ball (0 : Plane) R) =
      ENNReal.ofReal (2 * Real.pi * R^2) := by
  rw [(smoothScalarGraph_area isOpen_ball measurableSet_ball Subset.rfl (hemisphereHeight_contDiffOn R)).2]
  let f (r : ℝ) := ENNReal.ofReal (R / Real.sqrt (R^2-r^2))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hProfile :
      ∫⁻ x in ball (0 : Plane) R, ENNReal.ofReal (Real.sqrt (1 + ‖∇ (hemisphereHeight R) x‖^2)) =
        ∫⁻ x in ball (0 : Plane) R, f ‖x‖ :=
    setLIntegral_congr_fun measurableSet_ball fun _ hx => congrArg ENNReal.ofReal (hemisphereHeight_area_profile hx)
  have hRadial :
      ∫⁻ r in Ioo 0 R, ENNReal.ofReal r * f r = ENNReal.ofReal (R^2) := by
    rw [← hemisphere_radial_integral hR]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    dsimp only [f]
    rw [← ENNReal.ofReal_mul hr.1.le]
  rw [hProfile, euclidean_finTwo_lintegral_ball_radial R f hf, hRadial,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2*Real.pi)]

/-- The closed upper hemisphere has the same area as the open graph,
since the added equator has zero two-dimensional Hausdorff measure.

Math Workspace anchor: h-61377aa154e198ca
-/
theorem closedUpperHemisphere_area {R : ℝ} (hR : 0 < R) :
    normalizedHausdorffMeasure 2 (closedUpperHemisphere R) = ENNReal.ofReal (2 * Real.pi * R^2) := by
  rw [closedUpperHemisphere_eq_graph_union_equator hR, ← hemisphereOpenGraph_area hR]
  apply le_antisymm
  · exact (measure_union_le _ _).trans_eq (by rw [hemisphereEquator_area_zero, add_zero])
  · exact measure_mono subset_union_left

end MathLibrary.GeometricMeasureTheory
