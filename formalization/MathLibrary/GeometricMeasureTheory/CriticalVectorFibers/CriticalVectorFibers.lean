import MathLibrary.GeometricMeasureTheory.CriticalVectorFibers.CriticalVectorTaylor
import MathLibrary.GeometricMeasureTheory.CriticalVectorFibers.VectorCriticalGridMajorants
import MathLibrary.GeometricMeasureTheory.HausdorffNormalization.NormalizedHausdorffMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal Topology

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

private theorem grid_count_mul_scale_pow {d N : ℕ} {r L : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (h : (N : ℝ) ≤ L ^ d * (1 / r) ^ d) :
    (N : ℝ≥0∞) * (ENNReal.ofReal r) ^ d ≤ (ENNReal.ofReal L) ^ d := by
  have hCancel : (1 / r) ^ d * r ^ d = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ hr.ne', one_pow]
  have hReal := mul_le_mul_of_nonneg_right h (pow_nonneg hr.le d)
  rw [mul_assoc, hCancel, mul_one] at hReal
  have hCast := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow hr.le, ENNReal.ofReal_pow hL] at hCast
  exact hCast

/-- For a compact part of the actual critical set, the real
(d-k)-dimensional Hausdorff sizes of its fibers are almost everywhere zero.
The finite cover is indexed only by grid pieces that meet the fiber, including
the case d=k where every active piece costs one.

Math Workspace anchor: h-297ae29bdb8cd8d1
-/
theorem compactCriticalVectorFiber_hausdorff_ae_zero {d k : ℕ}
    (hk : 0 < k) (hkd : k ≤ d) {f : 𝔼[d] → 𝔼[k]} {U K : Set 𝔼[d]}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 f U) (hK : IsCompact K)
    (hCritical : K ⊆ vectorCriticalPoints f U) :
    ∀ᵐ t ∂(volume : Measure 𝔼[k]),
      μH[((d - k : ℕ) : ℝ)] (K ∩ f ⁻¹' {t}) = 0 := by
  classical
  rcases K.eq_empty_or_nonempty with hEmpty | hNonempty
  · simp [hEmpty]
  have hd : 0 < d := hk.trans_le hkd
  let m := d - k
  have hKU : K ⊆ U := fun _ hx => (hCritical hx).1
  obtain ⟨R, hR, hCoordinates, hGrid⟩ :=
    euclidean_diameterCoveringNumber_estimate hd hK.isBounded hNonempty
  have hDerivativeImage : IsCompact ((fderiv ℝ f) '' K) :=
    hK.image_of_continuousOn ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  obtain ⟨M, hM, hNormImage⟩ := hDerivativeImage.isBounded.exists_pos_norm_le
  have hNorm (x : 𝔼[d]) (hx : x ∈ K) : ‖fderiv ℝ f x‖ ≤ M :=
    hNormImage _ (mem_image_of_mem _ hx)
  let ε (n : ℕ) : ℝ := (1 / 2) ^ n
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₁ (n : ℕ) : ε n ≤ 1 :=
    pow_le_one₀ (n := n) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hεLimit : Tendsto ε atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  choose ρ hρ hTaylor using fun n => compact_uniform_vectorTaylor hU hF hK hKU (hε n)
  let r (n : ℕ) : ℝ := min (ρ n / 2) (ε n / 2)
  have hr (n : ℕ) : 0 < r n := lt_min (half_pos (hρ n)) (half_pos (hε n))
  have hrSmall (n : ℕ) : r n < 1 :=
    (min_le_right _ _).trans_lt (by linarith [hε₁ n])
  have hrLimit : Tendsto r atTop (𝓝 0) := by
    have hRight : Tendsto (fun n => ε n / 2) atTop (𝓝 0) := by
      simpa only [zero_div] using hεLimit.div_const 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRight
      (fun n => (hr n).le) (fun _ => min_le_right _ _)
  let scale (n : ℕ) := ENNReal.ofReal (r n)
  have hScaleLimit : Tendsto scale atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hrLimit
  let N (n : ℕ) : ℕ := ⌈2 * R * Real.sqrt d / r n⌉₊ ^ d
  have hError (n : ℕ) (x : 𝔼[d]) (hx : x ∈ K) (y : 𝔼[d]) (_hy : y ∈ K)
      (hxy : dist y x ≤ r n) : ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ ε n * dist y x :=
    hTaylor n x hx y ((hxy.trans (min_le_left _ _)).trans_lt (half_lt_self (hρ n)))
  choose P hCover hSub hCompact hDiam hVolume using fun n =>
    exists_vectorCriticalGrid_cover hd hk hK hR hCoordinates hM.le (hr n) (hε n).le (hε₁ n)
      (fun _ hx => (hCritical hx).2) hNorm (hError n)
  have hPieces (n : ℕ) (j : Fin (N n)) : MeasurableSet (f '' P n j) :=
    ((hCompact n j).image_of_continuousOn (hF.continuousOn.mono ((hSub n j).trans hKU))).measurableSet
  let L := 2 * R * Real.sqrt d + 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let C := (ENNReal.ofReal L) ^ d
  have hCount (n : ℕ) : (N n : ℝ≥0∞) * scale n ^ d ≤ C :=
    grid_count_mul_scale_pow (hr n) hL (hGrid (r n) ⟨hr n, hrSmall n⟩).2.2
  let cost (n : ℕ) := vectorFiberGridCost f (P n) m (scale n)
  have hMeas (n : ℕ) : Measurable (cost n) :=
    measurable_vectorFiberGridCost _ _ (hPieces n)
  have hIntegral (n : ℕ) : (∫⁻ t, cost n t) ≤ vectorCriticalBoxCoefficient k M (ε n) * C := by
    rw [show cost n = vectorFiberGridCost f (P n) m (scale n) by rfl,
      lintegral_vectorFiberGridCost volume m (scale n) (hPieces n)]
    calc
      _ ≤ ∑ _j : Fin (N n), scale n ^ m *
          (vectorCriticalBoxCoefficient k M (ε n) * scale n ^ k) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_right (hVolume n j) _
      _ = (N n : ℝ≥0∞) * (scale n ^ m * (vectorCriticalBoxCoefficient k M (ε n) * scale n ^ k)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = vectorCriticalBoxCoefficient k M (ε n) * ((N n : ℝ≥0∞) * scale n ^ d) := by
        calc
          _ = vectorCriticalBoxCoefficient k M (ε n) * ((N n : ℝ≥0∞) * (scale n ^ m * scale n ^ k)) := by
            ac_rfl
          _ = _ := by rw [← pow_add, Nat.sub_add_cancel hkd]
      _ ≤ _ := mul_le_mul_right (hCount n) _
  have hFactor : Tendsto (fun n => ENNReal.ofReal (2 * ε n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n => 2 * ε n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hεLimit.const_mul 2
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h
  have hWide : (ENNReal.ofReal (2 * (M + 1))) ^ (k - 1) ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hC : C ≠ ⊤ := by simp [C]
  have hBoundLimit : Tendsto (fun n => vectorCriticalBoxCoefficient k M (ε n) * C) atTop (𝓝 0) := by
    have hWideLimit : Tendsto (fun n => vectorCriticalBoxCoefficient k M (ε n)) atTop (𝓝 0) := by
      simpa only [vectorCriticalBoxCoefficient, zero_mul] using ENNReal.Tendsto.mul_const hFactor (Or.inr hWide)
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hWideLimit (Or.inr hC)
  have hIntZero : (∫⁻ t, liminf (fun n => cost n t) atTop) = 0 := by
    apply nonpos_iff_eq_zero.1
    calc
      _ ≤ liminf (fun n => ∫⁻ t, cost n t) atTop := lintegral_liminf_le hMeas
      _ ≤ liminf (fun n => vectorCriticalBoxCoefficient k M (ε n) * C) atTop :=
        liminf_le_liminf (Eventually.of_forall hIntegral)
      _ = 0 := hBoundLimit.liminf_eq
  filter_upwards [(lintegral_eq_zero_iff (Measurable.liminf hMeas)).1 hIntZero] with t ht
  let Active (n : ℕ) := {j : Fin (N n) // t ∈ f '' P n j}
  let Q (n : ℕ) (j : Active n) := P n j.1
  have hFibreCover (n : ℕ) : K ∩ f ⁻¹' {t} ⊆ ⋃ j : Active n, Q n j := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hCover n hx.1)
    exact mem_iUnion.2 ⟨⟨j, ⟨x, hj, hx.2⟩⟩, hj⟩
  have hMajor (n : ℕ) : (∑ j : Active n, ediam (Q n j) ^ (m : ℝ)) ≤ cost n t := by
    calc
      _ ≤ ∑ _j : Active n, scale n ^ m := Finset.sum_le_sum fun j _ => by
        simpa only [ENNReal.rpow_natCast] using pow_le_pow_left' (hDiam n j.1) m
      _ = cost n t := by
        dsimp only [Active, cost, vectorFiberGridCost]
        rw [← Finset.sum_subtype (p := fun j => t ∈ f '' P n j)
          (Finset.univ.filter (fun j : Fin (N n) => t ∈ f '' P n j))
          (fun j => by simp) (fun _ => scale n ^ m), Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : t ∈ f '' P n j <;> simp [hj]
  apply nonpos_iff_eq_zero.1
  calc
    _ ≤ liminf (fun n => ∑ j : Active n, ediam (Q n j) ^ (m : ℝ)) atTop :=
      hausdorffMeasure_le_liminf_sum (m : ℝ) (K ∩ f ⁻¹' {t}) scale hScaleLimit Q
        (Eventually.of_forall fun n j => hDiam n j.1) (Eventually.of_forall hFibreCover)
    _ ≤ liminf (fun n => cost n t) atTop := liminf_le_liminf (Eventually.of_forall hMajor)
    _ = 0 := ht

/-- For any C¹ map from an open Euclidean domain into a positive-dimensional
target of no larger dimension, the actual critical fibers have zero normalized
(d-k)-dimensional Hausdorff measure for Lebesgue-almost every target point.

Math Workspace anchor: h-297ae29bdb8cd8d1
-/
theorem criticalVectorLevelFiber_area_ae_zero {d k : ℕ}
    (hk : 0 < k) (hkd : k ≤ d) {f : 𝔼[d] → 𝔼[k]} {U : Set 𝔼[d]}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 f U) :
    ∀ᵐ t ∂(volume : Measure 𝔼[k]),
      normalizedHausdorffMeasure (d - k) (vectorCriticalPoints f U ∩ f ⁻¹' {t}) = 0 := by
  obtain ⟨K, hCompact, hUnion⟩ := vectorCriticalPoints_isSigmaCompact hU hF
  have hSubset (n : ℕ) : K n ⊆ vectorCriticalPoints f U := hUnion ▸ subset_iUnion K n
  have hAE := ae_all_iff.2 fun n =>
    compactCriticalVectorFiber_hausdorff_ae_zero hk hkd hU hF (hCompact n) (hSubset n)
  filter_upwards [hAE] with t ht
  rw [normalizedHausdorffMeasure, smul_apply, ← hUnion, iUnion_inter,
    measure_iUnion_null_iff.2 ht, smul_zero]

end MathLibrary.GeometricMeasureTheory
