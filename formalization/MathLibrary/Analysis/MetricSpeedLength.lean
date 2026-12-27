import MathLibrary.Analysis.MetricCurveLength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

namespace MathLibrary.Analysis.HasIntervalIntegralControlOn

open Filter Set MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {a b : ℝ} {m : ℝ → ℝ}

private theorem eventually_pos_add_mem_Icc {x : ℝ} (hx : x ∈ Ioo a b) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r ∧ x + r ∈ Icc a b := by
  have hSmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < b - x :=
    nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.mpr hx.2))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hSmall] with r hr hrSmall
  have hrPos : 0 < r := hr
  exact ⟨hrPos, ⟨by linarith [hx.1], by linarith⟩⟩

private theorem metric_speed_tendsto_right {x speed : ℝ} (hx : x ∈ Ioo a b)
    (hSpeed : Tendsto (fun r : ℝ => dist (γ (x + r)) (γ x) / |r|)
      (𝓝[{r : ℝ | r ≠ 0 ∧ x + r ∈ Icc a b}] 0) (𝓝 speed)) :
    Tendsto (fun r : ℝ => dist (γ (x + r)) (γ x) / |r|) (𝓝[>] 0) (𝓝 speed) := by
  apply hSpeed.mono_left
  refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
  exact (eventually_pos_add_mem_Icc hx).mono fun _ hr => ⟨hr.1.ne', hr.2⟩

/-- An integrable control that agrees almost everywhere with the actual metric
speed gives the exact length on every closed subinterval. -/
theorem eVariationOn_eq_integral_of_ae_metric_speed
    (h : HasIntervalIntegralControlOn γ a b m)
    (hSpeed : ∀ᵐ x ∂volume.restrict (Ioo a b),
      Tendsto (fun r : ℝ => dist (γ (x + r)) (γ x) / |r|)
        (𝓝[{r : ℝ | r ≠ 0 ∧ x + r ∈ Icc a b}] 0) (𝓝 (m x)))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    eVariationOn γ (Icc s t) = ENNReal.ofReal (∫ x in s..t, m x) := by
  let length (x : ℝ) := (eVariationOn γ (Icc a x)).toReal
  have hab : a ≤ b := hs.1.trans hs.2
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have finiteVariation {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
      eVariationOn γ (Icc u v) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.eVariationOn_le hu hv)
  have lengthDiff {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      length v - length u = (eVariationOn γ (Icc u v)).toReal := by
    have addLength : eVariationOn γ (Icc a u) + eVariationOn γ (Icc u v) =
        eVariationOn γ (Icc a v) := by
      simpa only [univ_inter] using eVariationOn.Icc_add_Icc γ (s := univ)
        hu.1 huv (mem_univ u)
    have addReal := congrArg ENNReal.toReal addLength
    rw [ENNReal.toReal_add (finiteVariation ha hu) (finiteVariation hu hv)] at addReal
    change length u + (eVariationOn γ (Icc u v)).toReal = length v at addReal
    linarith
  have controlLength : HasIntervalIntegralControlOn length a b m := by
    refine ⟨h.integrable, h.nonneg, ?_⟩
    intro u v hu hv huv
    rw [Real.dist_eq, abs_sub_comm, lengthDiff hu hv huv, abs_of_nonneg ENNReal.toReal_nonneg]
    exact h.length_toReal_le hu hv huv
  have acLength := controlLength.absolutelyContinuousOnInterval hab
  have derivLower : m ≤ᵐ[volume.restrict (Ioo a b)] deriv length := by
    change ∀ᵐ x ∂volume.restrict (Ioo a b), m x ≤ deriv length x
    rw [ae_restrict_iff' measurableSet_Ioo] at hSpeed ⊢
    filter_upwards [hSpeed, acLength.ae_differentiableAt] with x hxSpeed hxDiff
    intro hx
    have hxClosed : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
    have hxUnordered : x ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have hxDeriv : HasDerivAt length (deriv length x) x := (hxDiff hxUnordered).hasDerivAt
    refine le_of_tendsto_of_tendsto (metric_speed_tendsto_right hx (hxSpeed hx))
      hxDeriv.tendsto_slope_zero_right ?_
    filter_upwards [eventually_pos_add_mem_Icc hx] with r hr
    have hxr : x ≤ x + r := by linarith [hr.1]
    have hdist := eVariationOn.edist_le γ (right_mem_Icc.mpr hxr) (left_mem_Icc.mpr hxr)
    rw [edist_dist] at hdist
    have hdistReal := (ENNReal.ofReal_le_iff_le_toReal (finiteVariation hxClosed hr.2)).mp hdist
    rw [smul_eq_mul, lengthDiff hxClosed hr.2 hxr, abs_of_pos hr.1, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left hdistReal (inv_nonneg.mpr hr.1.le)
  have hSub : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hst, uIcc_of_le hab]
    exact Icc_subset_Icc hs.1 ht.2
  have integrableM := h.integrable.mono_set hSub
  have integrableDeriv := (acLength.mono hSub).intervalIntegrable_deriv
  have subLower : m ≤ᵐ[volume.restrict (Icc s t)] deriv length := by
    rw [restrict_Ioo_eq_restrict_Icc] at derivLower
    exact ae_mono (Measure.restrict_mono (Icc_subset_Icc hs.1 ht.2) le_rfl) derivLower
  refine le_antisymm (h.eVariationOn_le hs ht) ?_
  apply (ENNReal.ofReal_le_iff_le_toReal (finiteVariation hs ht)).mpr
  rw [← lengthDiff hs ht hst, ← (acLength.mono hSub).integral_deriv_eq_sub]
  exact intervalIntegral.integral_mono_ae_restrict hst integrableM integrableDeriv subLower

/-- The actual metric speed is almost everywhere no greater than any
integrable control of the curve. -/
theorem ae_metric_speed_le {g : ℝ → ℝ} (h : HasIntervalIntegralControlOn γ a b g)
    (hSpeed : ∀ᵐ x ∂volume.restrict (Ioo a b),
      Tendsto (fun r : ℝ => dist (γ (x + r)) (γ x) / |r|)
        (𝓝[{r : ℝ | r ≠ 0 ∧ x + r ∈ Icc a b}] 0) (𝓝 (m x))) :
    m ≤ᵐ[volume.restrict (Ioo a b)] g := by
  change ∀ᵐ x ∂volume.restrict (Ioo a b), m x ≤ g x
  rw [ae_restrict_iff' measurableSet_Ioo] at hSpeed ⊢
  filter_upwards [hSpeed, h.integrable.ae_hasDerivAt_integral] with x hxSpeed hxPrimitive
  intro hx
  have hab : a ≤ b := hx.1.le.trans hx.2.le
  have hxClosed : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
  have hxUnordered : x ∈ uIcc a b := by rwa [uIcc_of_le hab]
  have hInt {s : ℝ} (hs : s ∈ Icc a b) : IntervalIntegrable g volume a s := by
    apply h.integrable.mono_set
    rw [uIcc_of_le hs.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right hs.2
  have hDeriv : HasDerivAt (fun s => ∫ z in a..s, g z) (g x) x :=
    hxPrimitive hxUnordered a left_mem_uIcc
  refine le_of_tendsto_of_tendsto (metric_speed_tendsto_right hx (hxSpeed hx))
    hDeriv.tendsto_slope_zero_right ?_
  filter_upwards [eventually_pos_add_mem_Icc hx] with r hr
  have hxr : x ≤ x + r := by linarith [hr.1]
  have hChord := h.dist_le hxClosed hr.2 hxr
  rw [dist_comm] at hChord
  rw [smul_eq_mul, intervalIntegral.integral_interval_sub_left (hInt hr.2) (hInt hxClosed),
    abs_of_pos hr.1, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left hChord (inv_nonneg.mpr hr.1.le)


end MathLibrary.Analysis.HasIntervalIntegralControlOn
