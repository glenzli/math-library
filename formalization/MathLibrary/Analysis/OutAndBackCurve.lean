import MathLibrary.Analysis.MetricCurveLength
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace MathLibrary.Analysis

open Set Filter
open scoped ENNReal Topology

/-- The Euclidean curve `(1 - |1 - t|, 0)` runs from the origin to `(1, 0)` and back. -/
noncomputable def out_and_back_curve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 - |1 - t|)

private theorem out_and_back_left {t : ℝ} (ht : t ≤ 1) :
    out_and_back_curve t = EuclideanSpace.single 0 t := by
  simp [out_and_back_curve, abs_of_nonneg (sub_nonneg.mpr ht)]

private theorem out_and_back_right {t : ℝ} (ht : 1 ≤ t) :
    out_and_back_curve t = EuclideanSpace.single 0 (2 - t) := by
  rw [out_and_back_curve, abs_of_nonpos (sub_nonpos.mpr ht)]
  congr 1
  ring

private theorem out_and_back_dist (s t : ℝ) :
    dist (out_and_back_curve s) (out_and_back_curve t) = abs (|1 - s| - |1 - t|) := by
  simp only [out_and_back_curve, PiLp.dist_single_same, Real.dist_eq]
  rw [abs_sub_comm (1 - |1 - s|) (1 - |1 - t|)]
  congr 1
  ring

private theorem out_and_back_dist_of_same_side {s t : ℝ}
    (h : (s ≤ 1 ∧ t ≤ 1) ∨ (1 ≤ s ∧ 1 ≤ t)) :
    dist (out_and_back_curve s) (out_and_back_curve t) = |s - t| := by
  rw [out_and_back_dist]
  rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hs), abs_of_nonneg (sub_nonneg.mpr ht),
      show (1 - s) - (1 - t) = t - s by ring, abs_sub_comm]
  · rw [abs_of_nonpos (sub_nonpos.mpr hs), abs_of_nonpos (sub_nonpos.mpr ht),
      show -(1 - s) - -(1 - t) = s - t by ring]

/-- The two-sided metric speed is one, including at the turning time `t = 1`.

Math Workspace anchor: h-a244dc8a0bd6e345 Speed, total length, diameter and endpoints of the out-and-back curve.
-/
theorem out_and_back_metric_speed (t : ℝ) :
    Tendsto (fun h : ℝ => dist (out_and_back_curve (t + h)) (out_and_back_curve t) / |h|)
      (𝓝[≠] 0) (𝓝 1) := by
  have hTranslate : Tendsto (fun h : ℝ => t + h) (𝓝[≠] (0 : ℝ)) (𝓝 t) := by
    have hContinuous : ContinuousAt (fun h : ℝ => t + h) 0 :=
      (continuous_const.add continuous_id).continuousAt
    simpa only [add_zero] using hContinuous.tendsto.mono_left nhdsWithin_le_nhds
  have hChord : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ),
      dist (out_and_back_curve (t + h)) (out_and_back_curve t) = |h| := by
    rcases lt_trichotomy t 1 with ht | rfl | ht
    · filter_upwards [hTranslate.eventually (Iio_mem_nhds ht)] with h hh
      simpa only [add_sub_cancel_left] using
        out_and_back_dist_of_same_side (Or.inl ⟨(show t + h < 1 from hh).le, ht.le⟩)
    · exact Filter.Eventually.of_forall fun h => by
        rw [out_and_back_dist, show (1 : ℝ) - (1 + h) = -h by ring]
        simp
    · filter_upwards [hTranslate.eventually (Ioi_mem_nhds ht)] with h hh
      simpa only [add_sub_cancel_left] using
        out_and_back_dist_of_same_side (Or.inr ⟨(show 1 < t + h from hh).le, ht.le⟩)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hChord, self_mem_nhdsWithin] with h hdist hne
  have hh : h ≠ 0 := by simpa using hne
  rw [hdist, div_self (abs_ne_zero.mpr hh)]

private theorem smul_coordinate_axis (r : ℝ) :
    r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = EuclideanSpace.single 0 r := by
  ext j
  simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Away from the turn, the signed Euclidean velocities are the two unit axis vectors. -/
theorem out_and_back_vector_speeds :
    (∀ t < 1, HasDerivAt out_and_back_curve (EuclideanSpace.single 0 1) t) ∧
    (∀ t > 1, HasDerivAt out_and_back_curve (EuclideanSpace.single 0 (-1)) t) := by
  constructor
  · intro t ht
    have h := (hasDerivAt_id' t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    rw [one_smul] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with x hx
    rw [out_and_back_left (show x < 1 from hx).le, smul_coordinate_axis]
  · intro t ht
    have hLine : HasDerivAt (fun x : ℝ => 2 - x) (-1) t := by
      simpa using (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id' t)
    have h := hLine.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    rw [smul_coordinate_axis] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with x hx
    rw [out_and_back_right (show 1 < x from hx).le, smul_coordinate_axis]

/-- The image is exactly the unit interval in the horizontal Euclidean axis. -/
theorem out_and_back_image :
    out_and_back_curve '' Icc 0 2 = EuclideanSpace.single (0 : Fin 2) '' Icc (0 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hAbs : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨1 - |1 - t|, ⟨sub_nonneg.mpr hAbs, sub_le_self _ (abs_nonneg _)⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, ⟨hr.1, hr.2.trans (by norm_num)⟩, out_and_back_left hr.2⟩

private theorem out_and_back_lipschitz : LipschitzWith 1 out_and_back_curve := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [NNReal.coe_one, one_mul, out_and_back_dist]
  calc
    _ ≤ |(1 - s) - (1 - t)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = dist s t := by rw [show (1 - s) - (1 - t) = t - s by ring, Real.dist_eq, abs_sub_comm]

/-- Despite returning to the same point, the length is two, the image diameter is one,
and integrating the metric speed over the parameter interval gives two.

Math Workspace anchor: h-a244dc8a0bd6e345 Speed, total length, diameter and endpoints of the out-and-back curve.
-/
theorem out_and_back_length_diameter_and_endpoints :
    eVariationOn out_and_back_curve (Icc 0 2) = 2 ∧
    Metric.diam (out_and_back_curve '' Icc 0 2) = 1 ∧
    out_and_back_curve 2 = out_and_back_curve 0 ∧
    (∫ _ in (0 : ℝ)..2, (1 : ℝ)) = 2 := by
  have hsIntegral : (∫ _ in (0 : ℝ)..2, (1 : ℝ)) = 2 := by
    norm_num [intervalIntegral.integral_const]
  have hControl := hasIntervalIntegralControlOn_const_of_lipschitzOnWith (a := 0) (b := 2)
    out_and_back_lipschitz.lipschitzOnWith
  have hUpper : eVariationOn out_and_back_curve (Icc 0 2) ≤ 2 := by
    have h := hControl.eVariationOn_le (show (0 : ℝ) ∈ Icc 0 2 by norm_num)
      (show (2 : ℝ) ∈ Icc 0 2 by norm_num)
    simpa [hsIntegral] using h
  have hLower : 2 ≤ eVariationOn out_and_back_curve (Icc 0 2) := by
    have h := eVariationOn.sum_le_of_monotoneOn_Iic (f := out_and_back_curve)
      (s := Icc 0 2) (n := 2) (u := fun i : ℕ => (i : ℝ))
      (fun i _ j _ hij => by
        change (i : ℝ) ≤ (j : ℝ)
        exact_mod_cast hij)
      (fun i hi => by
        change (i : ℝ) ∈ Icc 0 2
        exact ⟨by positivity, by exact_mod_cast hi⟩)
    norm_num [Finset.sum_range_succ, edist_dist, out_and_back_dist] at h
    exact h
  have hAxis : Isometry (EuclideanSpace.single (0 : Fin 2) (𝕜 := ℝ)) := by
    apply Isometry.of_dist_eq
    intro a b
    rw [PiLp.dist_single_same]
  refine ⟨le_antisymm hUpper hLower, ?_, ?_, hsIntegral⟩
  · rw [out_and_back_image, hAxis.diam_image, Real.diam_Icc zero_le_one, sub_zero]
  · norm_num [out_and_back_curve]

end MathLibrary.Analysis
