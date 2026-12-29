import MathLibrary.GeometricMeasureTheory.RieszProjection.PlanarScalarProjection
import Mathlib.MeasureTheory.Measure.Hausdorff

noncomputable section

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The unit normal for a planar line at oriented normal angle `θ`. -/
abbrev crofton_normal (θ : ℝ) : Plane := planeUnitDirection θ

/-- The scalar orthogonal coordinate in direction `u` when `u` is a unit vector. -/
def crofton_projCLM (u : Plane) : Plane →L[ℝ] ℝ := innerSL ℝ u

def crofton_projection (u x : Plane) : ℝ := inner ℝ u x

@[simp]
theorem crofton_projCLM_apply (u x : Plane) :
    crofton_projCLM u x = crofton_projection u x := rfl

/-- The actual set of points of `E` on the line with normal `u` at signed offset `t`. -/
def crofton_line_fiber (E : Set Plane) (u : Plane) (t : ℝ) : Set Plane :=
  {x | x ∈ E ∧ crofton_projection u x = t}

/-- Each geometric intersection contributes one, including infinite fibres. -/
def crofton_count (E : Set Plane) (u : Plane) (t : ℝ) : ℝ≥0∞ :=
  (crofton_line_fiber E u t).encard.toENNReal

/-- The nonnegative sum over all actual intersections. -/
def crofton_weighted_count (E : Set Plane) (g : Plane → ℝ≥0∞) (u : Plane) (t : ℝ) : ℝ≥0∞ :=
  ∑' x : crofton_line_fiber E u t, g x

theorem crofton_projection_coordinates (u x : Plane) :
    crofton_projection u x = u 0 * x 0 + u 1 * x 1 := by
  rw [crofton_projection, PiLp.inner_apply, Fin.sum_univ_two]
  change x 0 * u 0 + x 1 * u 1 = _
  ring

@[simp]
theorem crofton_normal_zero_coordinate (θ : ℝ) : crofton_normal θ 0 = Real.cos θ := rfl

@[simp]
theorem crofton_normal_one_coordinate (θ : ℝ) : crofton_normal θ 1 = Real.sin θ := rfl

theorem continuous_crofton_normal : Continuous crofton_normal := by
  change Continuous planeUnitDirection
  unfold planeUnitDirection
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (continuous_pi fun i => by
      fin_cases i
      · exact Real.continuous_cos
      · exact Real.continuous_sin)

theorem crofton_projection_normal_eq_planeScalarProjection (θ : ℝ) (x : Plane) :
    crofton_projection (crofton_normal θ) x = planeScalarProjection θ x :=
  real_inner_comm _ _

theorem continuous_crofton_projection_normal :
    Continuous (fun p : ℝ × Plane => crofton_projection (crofton_normal p.1) p.2) := by
  simpa only [crofton_projection_normal_eq_planeScalarProjection] using
    continuous_planeScalarProjection

theorem crofton_weighted_count_one (E : Set Plane) (u : Plane) (t : ℝ) :
    crofton_weighted_count E (fun _ => 1) u t = crofton_count E u t :=
  ENNReal.tsum_set_one _

theorem lipschitzWith_crofton_projection_normal (θ : ℝ) :
    LipschitzWith 1 (crofton_projection (crofton_normal θ)) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    change dist (crofton_projCLM (crofton_normal θ) x)
      (crofton_projCLM (crofton_normal θ) y) ≤ (1 : ℝ) * dist x y
    rw [Real.dist_eq, ← map_sub]
    change |crofton_projection (crofton_normal θ) (x - y)| ≤ (1 : ℝ) * dist x y
    have h := abs_real_inner_le_norm (crofton_normal θ) (x - y)
    rw [norm_planeUnitDirection] at h
    simpa only [crofton_projection, dist_eq_norm] using h

end MathLibrary.GeometricMeasureTheory
