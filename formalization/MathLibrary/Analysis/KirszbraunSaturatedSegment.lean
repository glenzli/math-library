import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Extension of saturated two-point data

At an interior point the two Lipschitz balls are tangent. The unique value
is also attained by an explicit global rank-one affine map.
-/

open InnerProductSpace Metric Set
open scoped NNReal RealInnerProductSpace

namespace MathLibrary.Analysis.Kirszbraun

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K]

/-- The two radii at the interior point are the two fractions of the
saturated distance between the output centers. -/
theorem saturated_segment_radii {x₁ x₂ : H} {y₁ y₂ : K} {L t : ℝ}
    (hSat : ‖y₁ - y₂‖ = L * ‖x₁ - x₂‖) (ht : t ∈ Ioo 0 1) :
    L * dist (AffineMap.lineMap x₁ x₂ t) x₁ = t * dist y₁ y₂ ∧
      L * dist (AffineMap.lineMap x₁ x₂ t) x₂ = (1 - t) * dist y₁ y₂ := by
  have hDist : dist y₁ y₂ = L * dist x₁ x₂ := by simpa only [dist_eq_norm] using hSat
  constructor
  · rw [dist_lineMap_left, Real.norm_of_nonneg ht.1.le, hDist]
    ring
  · rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le), hDist]
    ring

/-- The two radius bounds are attained at every common point. The triangle
inequality between the centers is an equality there. -/
theorem saturated_segment_ball_distances {x₁ x₂ : H} {y₁ y₂ z : K} {L t : ℝ}
    (hSat : ‖y₁ - y₂‖ = L * ‖x₁ - x₂‖) (ht : t ∈ Ioo 0 1)
    (h₁ : z ∈ closedBall y₁ (L * dist (AffineMap.lineMap x₁ x₂ t) x₁))
    (h₂ : z ∈ closedBall y₂ (L * dist (AffineMap.lineMap x₁ x₂ t) x₂)) :
    dist y₁ z = t * dist y₁ y₂ ∧ dist z y₂ = (1 - t) * dist y₁ y₂ ∧
      dist y₁ z + dist z y₂ = dist y₁ y₂ := by
  obtain ⟨hr₁, hr₂⟩ := saturated_segment_radii hSat ht
  have hLeft := mem_closedBall.mp h₁
  have hRight := mem_closedBall.mp h₂
  rw [hr₁, dist_comm z y₁] at hLeft
  rw [hr₂] at hRight
  have hTri := dist_triangle y₁ z y₂
  have hSum : t * dist y₁ y₂ + (1 - t) * dist y₁ y₂ = dist y₁ y₂ := by ring
  exact ⟨by linarith only [hLeft, hRight, hTri, hSum],
    by linarith only [hLeft, hRight, hTri, hSum], by linarith only [hLeft, hRight, hTri, hSum]⟩

variable [InnerProductSpace ℝ K]

/-- The intersection of the two actual Lipschitz balls consists of the affine
interpolation of the two output centers. -/
theorem saturated_segment_ball_intersection {x₁ x₂ : H} {y₁ y₂ : K} {L t : ℝ}
    (hSat : ‖y₁ - y₂‖ = L * ‖x₁ - x₂‖) (ht : t ∈ Ioo 0 1) :
    closedBall y₁ (L * dist (AffineMap.lineMap x₁ x₂ t) x₁) ∩
      closedBall y₂ (L * dist (AffineMap.lineMap x₁ x₂ t) x₂) = {AffineMap.lineMap y₁ y₂ t} := by
  ext z
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨d₁, d₂, _⟩ := saturated_segment_ball_distances hSat ht h₁ h₂
    exact mem_singleton_iff.mpr (eq_lineMap_of_dist_eq_mul_of_dist_eq_mul d₁ d₂)
  · intro hz
    obtain rfl := mem_singleton_iff.mp hz
    obtain ⟨hr₁, hr₂⟩ := saturated_segment_radii hSat ht
    refine ⟨mem_closedBall.mpr ?_, mem_closedBall.mpr ?_⟩
    · rw [hr₁, dist_lineMap_left, Real.norm_of_nonneg ht.1.le]
    · rw [hr₂, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]

/-- The scalar coordinate along the input line is sent to the same affine
coordinate along the output line. -/
noncomputable def saturatedRankOneExtension (x₁ x₂ : H) (y₁ y₂ : K) (x : H) : K :=
  AffineMap.lineMap y₁ y₂ (⟪x₂ - x₁, x - x₁⟫_ℝ / ‖x₂ - x₁‖ ^ 2)

/-- Along the input line, the rank-one extension preserves the affine parameter. -/
theorem saturatedRankOneExtension_lineMap {x₁ x₂ : H} (hx : x₁ ≠ x₂) (y₁ y₂ : K) (t : ℝ) :
    saturatedRankOneExtension x₁ x₂ y₁ y₂ (AffineMap.lineMap x₁ x₂ t) = AffineMap.lineMap y₁ y₂ t := by
  have hNorm : 0 < ‖x₂ - x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.symm)
  have hLine : AffineMap.lineMap x₁ x₂ t - x₁ = t • (x₂ - x₁) := by
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
  rw [saturatedRankOneExtension, hLine, real_inner_smul_right, real_inner_self_eq_norm_sq,
    mul_div_assoc, div_self (sq_pos_of_pos hNorm).ne', mul_one]

/-- The actual rank-one extension on the whole input space has the prescribed
Lipschitz bound. -/
theorem saturatedRankOneExtension_lipschitz {x₁ x₂ : H} {y₁ y₂ : K} {L : ℝ}
    (hL : 0 ≤ L) (hx : x₁ ≠ x₂) (hSat : ‖y₁ - y₂‖ = L * ‖x₁ - x₂‖) :
    LipschitzWith (⟨L, hL⟩ : ℝ≥0) (saturatedRankOneExtension x₁ x₂ y₁ y₂) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun u v => ?_
  have hNorm : 0 < ‖x₂ - x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.symm)
  have hSq : 0 < ‖x₂ - x₁‖ ^ 2 := sq_pos_of_pos hNorm
  have hDist : dist y₁ y₂ = L * ‖x₂ - x₁‖ := by
    rw [dist_eq_norm, hSat, norm_sub_rev]
  simp only [saturatedRankOneExtension]
  rw [dist_lineMap_lineMap, Real.dist_eq, ← sub_div, ← inner_sub_right, sub_sub_sub_cancel_right,
    abs_div, abs_of_pos hSq, hDist, dist_eq_norm]
  change (|⟪x₂ - x₁, u - v⟫_ℝ| / ‖x₂ - x₁‖ ^ 2) * (L * ‖x₂ - x₁‖) ≤ L * ‖u - v‖
  calc
    _ ≤ (‖x₂ - x₁‖ * ‖u - v‖ / ‖x₂ - x₁‖ ^ 2) * (L * ‖x₂ - x₁‖) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) hSq.le)
        (mul_nonneg hL hNorm.le)
    _ = _ := by field_simp [hNorm.ne']

/-- The affine value is the only attainable value, and it is
attained by a global extension preserving the prescribed Lipschitz constant.

Math Workspace anchor: h-c0d6061f6457fb5c 饱和线段上的唯一延拓值
-/
theorem saturated_segment_extension_values {x₁ x₂ : H} {y₁ y₂ : K} {L t : ℝ}
    (hL : 0 < L) (hx : x₁ ≠ x₂) (hSat : ‖y₁ - y₂‖ = L * ‖x₁ - x₂‖) (ht : t ∈ Ioo 0 1) :
    {z : K | ∃ F : H → K, LipschitzWith (⟨L, hL.le⟩ : ℝ≥0) F ∧
      F x₁ = y₁ ∧ F x₂ = y₂ ∧ F ((1 - t) • x₁ + t • x₂) = z} =
      {(1 - t) • y₁ + t • y₂} := by
  rw [← AffineMap.lineMap_apply_module x₁ x₂ t, ← AffineMap.lineMap_apply_module y₁ y₂ t]
  ext z
  constructor
  · rintro ⟨F, hF, h₁, h₂, hZ⟩
    let x₀ := AffineMap.lineMap x₁ x₂ t
    have hv₁ := hF.dist_le_mul x₀ x₁
    have hv₂ := hF.dist_le_mul x₀ x₂
    change F x₀ = z at hZ
    rw [hZ, h₁] at hv₁
    rw [hZ, h₂] at hv₂
    have hBall : z ∈ closedBall y₁ (L * dist x₀ x₁) ∩ closedBall y₂ (L * dist x₀ x₂) :=
      ⟨mem_closedBall.mpr hv₁, mem_closedBall.mpr hv₂⟩
    rw [saturated_segment_ball_intersection hSat ht] at hBall
    exact hBall
  · intro hz
    refine ⟨saturatedRankOneExtension x₁ x₂ y₁ y₂,
      saturatedRankOneExtension_lipschitz hL.le hx hSat, ?_, ?_, ?_⟩
    · simpa only [AffineMap.lineMap_apply_zero] using saturatedRankOneExtension_lineMap hx y₁ y₂ 0
    · simpa only [AffineMap.lineMap_apply_one] using saturatedRankOneExtension_lineMap hx y₁ y₂ 1
    · exact (saturatedRankOneExtension_lineMap hx y₁ y₂ t).trans (mem_singleton_iff.mp hz).symm

end MathLibrary.Analysis.Kirszbraun
