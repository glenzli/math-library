import MathLibrary.GeometricMeasureTheory.RegularScalarCoarea.CountableRegularCoarea
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Metric Set
open scoped ENNReal Gradient Pointwise RealInnerProductSpace

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The original squared-radius map on actual Euclidean space.

Math Workspace anchor: h-d6835dec9df097f3
-/
noncomputable def euclideanSquaredRadius {d : ℕ} (x : 𝔼[d]) : ℝ := ‖x‖^2

/-- Math Workspace anchor: h-d6835dec9df097f3
-/
theorem euclideanSquaredRadius_contDiff (d : ℕ) :
    ContDiff ℝ 1 (@euclideanSquaredRadius d) :=
  contDiff_norm_sq ℝ

/-- Gradient of squared radius, including at the center.

Math Workspace anchor: h-d6835dec9df097f3
-/
theorem euclideanSquaredRadius_gradient {d : ℕ} (x : 𝔼[d]) :
    ∇ (@euclideanSquaredRadius d) x = (2 : ℝ) • x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

/-- Math Workspace anchor: h-d6835dec9df097f3
-/
theorem euclideanSquaredRadius_gradient_norm {d : ℕ} (x : 𝔼[d]) :
    ‖∇ (@euclideanSquaredRadius d) x‖ = 2 * ‖x‖ := by
  rw [euclideanSquaredRadius_gradient, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- The regular region in the ball is exactly the punctured ball.

Math Workspace anchor: h-d6835dec9df097f3
-/
theorem euclideanSquaredRadius_regular_ball (d : ℕ) (R : ℝ) :
    scalarRegularPoints (@euclideanSquaredRadius d) (ball 0 R) = ball 0 R \ {0} := by
  ext x
  change (x ∈ ball (0 : 𝔼[d]) R ∧ ∇ (@euclideanSquaredRadius d) x ≠ 0) ↔
    x ∈ ball (0 : 𝔼[d]) R ∧ x ≠ 0
  rw [euclideanSquaredRadius_gradient]
  simp

/-- At an admissible height the actual regular level fiber in the ball
is precisely the concentric Euclidean sphere.

Math Workspace anchor: h-d6835dec9df097f3
-/
theorem euclideanSquaredRadius_regular_fiber {d : ℕ} {R t : ℝ} (hR : 0 < R) (ht : t ∈ Ioo 0 (R^2)) :
    scalarRegularPoints (@euclideanSquaredRadius d) (ball 0 R) ∩
      (@euclideanSquaredRadius d) ⁻¹' {t} = sphere (0 : 𝔼[d]) (Real.sqrt t) := by
  rw [euclideanSquaredRadius_regular_ball]
  ext x
  simp only [mem_inter_iff, mem_diff, mem_preimage, mem_singleton_iff, mem_ball, dist_zero_right,
    mem_sphere, euclideanSquaredRadius]
  have hSqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
  have hsR : Real.sqrt t < R := (sq_lt_sq₀ hSqrt.le hR.le).mp
    (by rw [Real.sq_sqrt ht.1.le]; exact ht.2)
  constructor
  · rintro ⟨_,htx⟩
    exact (sq_eq_sq₀ (norm_nonneg x) hSqrt.le).mp (htx.trans (Real.sq_sqrt ht.1.le).symm)
  · intro hx
    refine ⟨⟨hx ▸ hsR, ?_⟩, hx ▸ Real.sq_sqrt ht.1.le⟩
    intro hzero
    rw [hzero, norm_zero] at hx
    exact hSqrt.ne' hx.symm

/-- No point of the true regular region occurs at zero or outside the
squared-radius range of the open ball.

Math Workspace anchor: h-d6835dec9df097f3
-/
theorem euclideanSquaredRadius_regular_fiber_empty {d : ℕ} {R t : ℝ} (hR : 0 < R)
    (ht : t ∉ Ioo 0 (R^2)) :
    scalarRegularPoints (@euclideanSquaredRadius d) (ball 0 R) ∩
      (@euclideanSquaredRadius d) ⁻¹' {t} = (∅ : Set 𝔼[d]) := by
  rw [euclideanSquaredRadius_regular_ball]
  refine eq_empty_iff_forall_notMem.2 fun x hx => ht ?_
  have htx : ‖x‖^2 = t := hx.2
  have hxR : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx.1.1
  rw [← htx]
  exact ⟨sq_pos_of_pos (norm_pos_iff.mpr hx.1.2),
    (sq_lt_sq₀ (norm_nonneg x) hR.le).mpr hxR⟩

/-- Normalization by the unit cube retains the intrinsic dilation factor
on the actual sphere, namely the m-th power of the radius.

Math Workspace anchor: h-d6835dec9df097f3
-/
theorem normalizedHausdorffMeasure_sphere_scale {d : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r) :
    normalizedHausdorffMeasure m (sphere (0 : 𝔼[d]) r) =
      (ENNReal.ofReal r)^m * normalizedHausdorffMeasure m (sphere (0 : 𝔼[d]) 1) := by
  have hScale : r • sphere (0 : 𝔼[d]) 1 = sphere 0 r := by
    rw [smul_sphere' hr.ne', smul_zero, Real.norm_of_nonneg hr.le, mul_one]
  rw [← hScale]
  simp only [normalizedHausdorffMeasure, Measure.smul_apply,
    Measure.hausdorffMeasure_smul₀ (show (0 : ℝ) ≤ (m : ℝ) by positivity) hr.ne',
    NNReal.rpow_natCast]
  have hn : (↑‖r‖₊ : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [ENNReal.ofReal_eq_coe_nnreal (show 0 ≤ r from hr.le)]
    congr 1
    exact NNReal.eq (Real.norm_of_nonneg hr.le)
  change (hausdorffCubeConstant m)⁻¹ *
      ((↑(‖r‖₊ ^ m) : ℝ≥0∞) * (Measure.hausdorffMeasure (m : ℝ)) (sphere (0 : 𝔼[d]) 1)) =
    (ENNReal.ofReal r)^m * ((hausdorffCubeConstant m)⁻¹ *
      (Measure.hausdorffMeasure (m : ℝ)) (sphere (0 : 𝔼[d]) 1))
  rw [ENNReal.coe_pow, hn]
  ac_rfl

end MathLibrary.GeometricMeasureTheory
