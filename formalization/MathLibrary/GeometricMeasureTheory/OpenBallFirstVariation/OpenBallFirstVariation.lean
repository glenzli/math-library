import MathLibrary.GeometricMeasureTheory.OpenBallMinkowskiEquality.MinkowskiVolumeHomogeneity
import MathLibrary.GeometricMeasureTheory.SquaredRadiusBallLaw.SquaredRadiusBallPushforward
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise Topology

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "ω[" d "]" => Measure.real (volume : Measure 𝔼[d]) (ball 0 1)

private theorem real_volume_centered_ball_for_variation {d : ℕ} {r : ℝ} (hr : 0 < r) :
    (volume : Measure 𝔼[d]).real (ball 0 r) = ω[d] * r ^ d := by
  simpa only [measureReal_def, smul_unitBall hr.ne', Real.norm_of_nonneg hr.le, mul_comm] using
    minkowski_volume_toReal_smul hr.le (ball (0 : 𝔼[d]) 1)

/-- The centered positive-radius Minkowski sum is the actual enlarged open ball,
whose real Lebesgue volume is the unit-ball volume times the new radius to the dimension.

Math Workspace anchor: h-5f371af6577b95e4
-/
theorem centered_open_ball_parallel_volume {d : ℕ} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    let K := ball (0 : 𝔼[d]) R + ball 0 ρ
    K = ball 0 (R + ρ) ∧ (volume : Measure 𝔼[d]).real K = ω[d] * (R + ρ) ^ d := by
  dsimp only
  have hSum : ball (0 : 𝔼[d]) R + ball 0 ρ = ball 0 (R + ρ) := by
    simpa only [add_zero] using ball_add_ball hR hρ (0 : 𝔼[d]) 0
  exact ⟨hSum, hSum.symm ▸ real_volume_centered_ball_for_variation (add_pos hR hρ)⟩

/-- The difference quotient uses the original ball's true measure as its base value.
The limit is taken through strictly positive outer radii.

Math Workspace anchor: h-5f371af6577b95e4
-/
theorem centered_open_ball_first_variation {d : ℕ} {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ρ : ℝ => ((volume : Measure 𝔼[d]).real (ball 0 R + ball 0 ρ) -
      (volume : Measure 𝔼[d]).real (ball 0 R)) / ρ) (𝓝[>] (0 : ℝ))
      (𝓝 ((d : ℝ) * ω[d] * R ^ (d - 1))) := by
  have hp : HasDerivAt (fun r : ℝ => ω[d] * r ^ d) ((d : ℝ) * ω[d] * R ^ (d - 1)) R := by
    simpa only [id_eq, mul_one, mul_assoc, mul_left_comm] using (((hasDerivAt_id R).fun_pow d).const_mul ω[d])
  apply hp.tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρpos : 0 < ρ := hρ
  have hVolume := (centered_open_ball_parallel_volume (d := d) hR hρpos).2
  rw [hVolume, real_volume_centered_ball_for_variation (d := d) hR, smul_eq_mul, div_eq_mul_inv,
    mul_comm ρ⁻¹]

/-- The ball coefficient is the true normalized codimension-one measure of its frontier.

Math Workspace anchor: h-5f371af6577b95e4
-/
theorem centered_open_ball_boundary_real_measure {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    (normalizedHausdorffMeasure (d - 1) : Measure 𝔼[d]).real (frontier (ball 0 R)) =
      (d : ℝ) * ω[d] * R ^ (d - 1) := by
  cases d with
  | zero => omega
  | succ m =>
    rw [frontier_ball _ hR.ne']
    change (normalizedHausdorffMeasure m : Measure 𝔼[m + 1]).real (sphere 0 R) =
      (((m + 1 : ℕ)) : ℝ) * ω[m + 1] * R ^ m
    rw [measureReal_def, normalizedHausdorffMeasure_sphere_scale m hR,
      normalizedHausdorffMeasure_unitSphere_eq_volume m]
    simp only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
      ENNReal.toReal_natCast]
    ring

/-- The positive-radius volume difference quotient tends to the actual area of the sphere. -/
theorem centered_open_ball_first_variation_eq_boundary_area {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ρ : ℝ => ((volume : Measure 𝔼[d]).real (ball 0 R + ball 0 ρ) -
      (volume : Measure 𝔼[d]).real (ball 0 R)) / ρ) (𝓝[>] (0 : ℝ))
      (𝓝 ((normalizedHausdorffMeasure (d - 1) : Measure 𝔼[d]).real (frontier (ball 0 R)))) := by
  rw [centered_open_ball_boundary_real_measure hd hR]
  exact centered_open_ball_first_variation hR

end MathLibrary.GeometricMeasureTheory
