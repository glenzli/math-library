import MathLibrary.GeometricMeasureTheory.BoxCovers.EuclideanBoxDimension
import MathLibrary.GeometricMeasureTheory.GridDiameterComparison.GridDiameterSubdivision
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Grid counts give the same lower and upper box dimensions
-/

namespace MathLibrary.GeometricMeasureTheory

open Bornology Filter Set
open scoped Topology

/-- The logarithmic quotient using the actual occupied half-open grid cells.

Math Workspace anchor: h-418cf237220a935c
-/
noncomputable def gridCoveringExponent {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) : ℝ :=
  Real.log (gridCoverCount r E : ℝ) / Real.log (1 / r)

/-- The lower limit using grid counts at all small positive scales.

Math Workspace anchor: h-418cf237220a935c
-/
noncomputable def lowerGridBoxDimension {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Filter.liminf (gridCoveringExponent E) boxScaleFilter

/-- The upper limit using grid counts at all small positive scales.

Math Workspace anchor: h-418cf237220a935c
-/
noncomputable def upperGridBoxDimension {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Filter.limsup (gridCoveringExponent E) boxScaleFilter

/-- The logarithmic difference of the two positive counts stays between
two scale-independent constants.

Math Workspace anchor: h-418cf237220a935c
-/
theorem grid_log_count_difference_bounds {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) (hne : E.Nonempty) :
    -(d : ℝ) * Real.log (⌈Real.sqrt d⌉₊ : ℝ) ≤
      Real.log (gridCoverCount r E : ℝ) - Real.log (diameterCoveringNumber r E : ℝ) ∧
    Real.log (gridCoverCount r E : ℝ) - Real.log (diameterCoveringNumber r E : ℝ) ≤
      (d : ℝ) * Real.log 2 := by
  have hN : 0 < (diameterCoveringNumber r E : ℝ) := by
    exact_mod_cast diameterCoveringNumber_pos hr
      (hE.isCompact_closure.totallyBounded.subset subset_closure) hne
  have hM : 0 < (gridCoverCount r E : ℝ) := by exact_mod_cast gridCoverCount_pos hr hE hne
  have hq : 0 < (⌈Real.sqrt d⌉₊ : ℝ) := by exact_mod_cast ceilSqrtDimension_pos hd
  constructor
  · have hCover : (diameterCoveringNumber r E : ℝ) ≤
        (⌈Real.sqrt d⌉₊ : ℝ)^d * (gridCoverCount r E : ℝ) := by
      exact_mod_cast diameterCoveringNumber_le_ceilSqrt_pow_mul_gridCoverCount hd hr hE
    have h := Real.log_le_log hN hCover
    rw [Real.log_mul (pow_ne_zero d hq.ne') hM.ne', Real.log_pow _ d] at h
    linarith only [h]
  · have h := Real.log_le_log hM (gridCoveringNumber_two_sided hd hr hE).2
    rw [Real.log_mul (pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)) hN.ne', Real.log_pow _ d] at h
    linarith only [h]

private theorem gridBoxScaleFilter_eq_nhdsGT : boxScaleFilter = 𝓝[>] (0 : ℝ) :=
  nhdsWithin_Ioo_eq_nhdsGT zero_lt_one

private theorem log_gridBoxScale_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < Real.log (1 / r) :=
  Real.log_pos ((lt_div_iff₀ hr.1).2 (by simpa only [one_mul] using hr.2))

private theorem tendsto_const_div_log_gridBoxScale (C : ℝ) :
    Tendsto (fun r : ℝ => C / Real.log (1 / r)) boxScaleFilter (𝓝 0) := by
  have hLog : Tendsto (fun r : ℝ => Real.log (1 / r)) boxScaleFilter atTop := by
    rw [gridBoxScaleFilter_eq_nhdsGT]
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  simpa only [div_eq_mul_inv, mul_zero] using hLog.inv_tendsto_atTop.const_mul C

/-- Dividing by log(1/r) makes the difference tend to zero through all
positive scales small enough for the logarithmic quotients.

Math Workspace anchor: h-418cf237220a935c
-/
theorem gridCoveringExponent_sub_tendsto_zero {d : ℕ} (hd : 0 < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) (hne : E.Nonempty) :
    Tendsto (fun r => gridCoveringExponent E r - boxCoveringExponent E r) boxScaleFilter (𝓝 0) := by
  let L := -(d : ℝ) * Real.log (⌈Real.sqrt d⌉₊ : ℝ)
  let U := (d : ℝ) * Real.log 2
  have hRatios : ∀ᶠ r in boxScaleFilter,
      L / Real.log (1 / r) ≤ gridCoveringExponent E r - boxCoveringExponent E r ∧
      gridCoveringExponent E r - boxCoveringExponent E r ≤ U / Real.log (1 / r) := by
    have hScales : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
    filter_upwards [hScales] with r hr
    have hLog := log_gridBoxScale_pos hr
    obtain ⟨hLower, hUpper⟩ := grid_log_count_difference_bounds hd hr.1 hE hne
    rw [gridCoveringExponent, boxCoveringExponent, ← sub_div]
    exact ⟨div_le_div_of_nonneg_right hLower hLog.le, div_le_div_of_nonneg_right hUpper hLog.le⟩
  exact (tendsto_const_div_log_gridBoxScale L).squeeze' (tendsto_const_div_log_gridBoxScale U)
    (hRatios.mono fun _ h => h.1) (hRatios.mono fun _ h => h.2)

private theorem boxCoveringExponent_gridComparison_bounded {d : ℕ} (hd : 0 < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) (hne : E.Nonempty) :
    boxScaleFilter.IsBoundedUnder (· ≤ ·) (boxCoveringExponent E) ∧
      boxScaleFilter.IsBoundedUnder (· ≥ ·) (boxCoveringExponent E) := by
  obtain ⟨R, hR, _, hEstimate⟩ := euclidean_diameterCoveringNumber_estimate hd hE hne
  let C := (2 * R * Real.sqrt d + 1)^d
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hScales : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have hBelow : ∀ᶠ r in boxScaleFilter, 0 ≤ boxCoveringExponent E r := by
    filter_upwards [hScales] with r hr
    have hN : 1 ≤ (diameterCoveringNumber r E : ℝ) := by exact_mod_cast (hEstimate r hr).1
    exact div_nonneg (Real.log_nonneg hN) (log_gridBoxScale_pos hr).le
  have hRatio : ∀ᶠ r in boxScaleFilter,
      boxCoveringExponent E r ≤ (d : ℝ) + Real.log C / Real.log (1 / r) := by
    filter_upwards [hScales] with r hr
    have hrpos := hr.1
    have hLog := log_gridBoxScale_pos hr
    have hN : 0 < (diameterCoveringNumber r E : ℝ) := by exact_mod_cast (hEstimate r hr).1
    have hBound : (diameterCoveringNumber r E : ℝ) ≤ C * (1 / r)^d :=
      (Nat.cast_le.2 (hEstimate r hr).2.1).trans (hEstimate r hr).2.2
    have h := Real.log_le_log hN hBound
    rw [Real.log_mul hC.ne' (by positivity : (1 / r)^d ≠ 0), Real.log_pow (1 / r) d] at h
    unfold boxCoveringExponent
    apply (div_le_iff₀ hLog).2
    rw [add_mul, div_mul_cancel₀ _ hLog.ne']
    simpa only [add_comm] using h
  have hSmall : ∀ᶠ r in boxScaleFilter, Real.log C / Real.log (1 / r) < 1 :=
    (tendsto_const_div_log_gridBoxScale (Real.log C)).eventually (Iio_mem_nhds zero_lt_one)
  have hAbove : ∀ᶠ r in boxScaleFilter, boxCoveringExponent E r ≤ (d : ℝ) + 1 :=
    (hRatio.and hSmall).mono fun _ h => h.1.trans (add_le_add_right h.2.le _)
  exact ⟨isBoundedUnder_of_eventually_le hAbove, isBoundedUnder_of_eventually_ge hBelow⟩

/-- Replacing the least diameter covering number by the occupied grid count
preserves both actual box dimension limits.

Math Workspace anchor: h-418cf237220a935c
-/
theorem gridBoxDimensions_eq_boxDimensions {d : ℕ} (hd : 0 < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) (hne : E.Nonempty) :
    lowerGridBoxDimension E = lowerBoxDimension E ∧ upperGridBoxDimension E = upperBoxDimension E := by
  letI : NeBot boxScaleFilter := by
    rw [gridBoxScaleFilter_eq_nhdsGT]
    infer_instance
  let u := boxCoveringExponent E
  let v := fun r => gridCoveringExponent E r - u r
  have hv : Tendsto v boxScaleFilter (𝓝 0) := gridCoveringExponent_sub_tendsto_zero hd hE hne
  have hAdd : u + v = gridCoveringExponent E := by
    funext r
    change u r + (gridCoveringExponent E r - u r) = gridCoveringExponent E r
    ring
  have ⟨huAbove, huBelow⟩ := boxCoveringExponent_gridComparison_bounded hd hE hne
  have hvAbove : boxScaleFilter.IsBoundedUnder (· ≤ ·) v := (isBounded_le_nhds (0 : ℝ)).mono hv
  have hvBelow : boxScaleFilter.IsBoundedUnder (· ≥ ·) v := (isBounded_ge_nhds (0 : ℝ)).mono hv
  have hvInf := hv.liminf_eq
  have hvSup := hv.limsup_eq
  change liminf (gridCoveringExponent E) boxScaleFilter = liminf u boxScaleFilter ∧
    limsup (gridCoveringExponent E) boxScaleFilter = limsup u boxScaleFilter
  rw [← hAdd]
  constructor
  · apply le_antisymm
    · simpa only [add_comm v u, hvSup, zero_add] using
        liminf_add_le (u := v) (v := u) hvBelow hvAbove huBelow huAbove.isCoboundedUnder_ge
    · simpa only [hvInf, add_zero] using
        le_liminf_add huBelow huAbove hvBelow hvAbove.isCoboundedUnder_ge
  · apply le_antisymm
    · simpa only [hvSup, add_zero] using
        limsup_add_le huBelow huAbove hvBelow.isCoboundedUnder_le hvAbove
    · simpa only [hvInf, add_zero] using
        le_limsup_add huAbove huBelow.isCoboundedUnder_le hvAbove hvBelow

end MathLibrary.GeometricMeasureTheory
