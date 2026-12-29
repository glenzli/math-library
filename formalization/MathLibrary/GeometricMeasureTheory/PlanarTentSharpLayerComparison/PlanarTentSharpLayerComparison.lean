import MathLibrary.GeometricMeasureTheory.PlanarTentSharpLayerComparison.PlanarTentLayerPerimeterIntegral
import MathLibrary.GeometricMeasureTheory.PlanarTentSharpLayerComparison.PlanarTentBVVariation
import MathLibrary.GeometricMeasureTheory.PlanarTentSharpLayerComparison.PlanarTentL2

/-! # Sharp layer identities for the planar radial tent -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- For the real planar tent, the integral of the true distributional
perimeters agrees with the separately proved total variation supremum.

Math Workspace anchor: h-26dd383269b17df7
-/
theorem planar_radial_tent_coarea_identity {R : ℝ} (hR : 0 < R) :
    (∫ t in Ioi (0 : ℝ), (bvEuclideanPerimeter {x | t < planarRadialTent R x}).toReal) =
      (euclideanDistributionalVariation (planarRadialTent R)).toReal := by
  rw [planar_radial_tent_integral_layer_perimeter hR,
    planar_radial_tent_distributional_variation hR, ENNReal.toReal_ofReal (by positivity)]

/-- All planar layer bounds are exact, including their integral with the sharp
planar constant. The equality uses actual Lebesgue area and actual variation. -/
theorem planar_radial_tent_sharp_root_area_identity {R : ℝ} (hR : 0 < R) :
    (∫ t in Ioi (0 : ℝ), Real.sqrt ((volume : Measure Plane).real {x | t < planarRadialTent R x})) =
      (euclideanDistributionalVariation (planarRadialTent R)).toReal / (2 * Real.sqrt Real.pi) := by
  rw [integral_planar_radial_tent_layer_root hR, planar_radial_tent_distributional_variation hR,
    ENNReal.toReal_ofReal (by positivity)]
  have hSqrt := Real.sq_sqrt Real.pi_pos.le
  apply (eq_div_iff (by positivity : 2 * Real.sqrt Real.pi ≠ 0)).mpr
  linear_combination R * hSqrt

/-- The full values and strict inequality of the tent example, including
the exact isoperimetric equality on each nonempty positive layer.

Math Workspace anchor: h-8f4ef501b1e7ec3f
-/
theorem planar_radial_tent_sharp_bv_comparison {R : ℝ} (hR : 0 < R) :
    euclideanDistributionalVariation (planarRadialTent R) = ENNReal.ofReal (Real.pi * R) ∧
    eLpNorm (planarRadialTent R) 2 (volume : Measure Plane) =
      ENNReal.ofReal (R * Real.sqrt (Real.pi / 6)) ∧
    (∫ t in Ioi (0 : ℝ), Real.sqrt ((volume : Measure Plane).real {x | t < planarRadialTent R x})) =
      R * Real.sqrt Real.pi / 2 ∧
    (eLpNorm (planarRadialTent R) 2 (volume : Measure Plane)).toReal <
      (euclideanDistributionalVariation (planarRadialTent R)).toReal / (2 * Real.sqrt Real.pi) ∧
    ∀ t > 0, {x : Plane | t < planarRadialTent R x}.Nonempty →
      (bvEuclideanPerimeter {x : Plane | t < planarRadialTent R x}).toReal =
        (2 * Real.sqrt Real.pi) * Real.sqrt ((volume : Measure Plane).real {x | t < planarRadialTent R x}) := by
  refine ⟨planar_radial_tent_distributional_variation hR, eLpNorm_planar_radial_tent_two hR,
    integral_planar_radial_tent_layer_root hR, ?_,
    fun _ ht hNonempty => planar_radial_tent_nonempty_layer_isoperimetric_equality hR ht hNonempty⟩
  rw [← planar_radial_tent_sharp_root_area_identity hR]
  exact planar_radial_tent_norm_lt_layer_integral hR

end MathLibrary.GeometricMeasureTheory
