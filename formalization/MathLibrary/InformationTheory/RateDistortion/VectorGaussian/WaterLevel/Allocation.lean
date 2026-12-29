import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.WaterLevel.WaterLevel
import Mathlib.Algebra.BigOperators.Field

/-!
# The logarithmic supporting inequality for reverse water-filling
-/

open scoped BigOperators Topology NNReal
open Classical Set Filter

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

variable {ι : Type*} [Fintype ι]

def allocationRate (spectrum d : ι → ℝ) : ℝ := ∑ i, max 0 (Real.log (spectrum i/d i))/2

theorem logPlus_eq_log_clip (l t : ℝ) (hl : 0 < l) (ht : 0 < t) :
    max 0 (Real.log (l/t)) = Real.log (l/min l t) := by
  by_cases htL : t ≤ l
  · rw [min_eq_right htL, max_eq_right (Real.log_nonneg ((one_le_div ht).mpr htL))]
  · have hlt := (lt_of_not_ge htL).le
    rw [min_eq_left hlt, div_self hl.ne', Real.log_one,
      max_eq_left (Real.log_nonpos (by positivity) ((div_le_one ht).mpr hlt))]

theorem coordinate_waterFill_tangent (l s b : ℝ) (hl : 0 ≤ l) (hs : 0 < s)
    (hb₀ : 0 ≤ b) (hb : 0 < l → 0 < b) :
    max 0 (Real.log (l/s))/2 - (min l b-min l s)/(2*s) ≤ max 0 (Real.log (l/b))/2 := by
  rcases hl.eq_or_lt with hl | hl
  · have hz : l = 0 := hl.symm
    have hm : min l s = 0 := by rw [hz, min_eq_left hs.le]
    have hzero : min l b = 0 := by rw [hz, min_eq_left hb₀]
    rw [hm, hzero, hz]
    simp
  · let r := min l s
    let d := min l b
    have hr : 0 < r := lt_min hl hs
    have hd : 0 < d := lt_min hl (hb hl)
    have hr₁ : r ≤ s := min_le_right _ _
    have hd₁ : d ≤ l := min_le_left _ _
    have hlog : Real.log (d/r) ≤ (d-r)/r := by
      simpa only [sub_div, div_self hr.ne'] using Real.log_le_sub_one_of_pos (div_pos hd hr)
    have hratio : Real.log (l/r)-Real.log (l/d) = Real.log (d/r) := by
      rw [Real.log_div hl.ne' hr.ne', Real.log_div hl.ne' hd.ne', Real.log_div hd.ne' hr.ne']
      ring
    have hsign : (r-d)/s ≤ (r-d)/r := by
      by_cases hs' : s ≤ l
      · have he : r = s := min_eq_right hs'
        rw [he]
      · have he : r = l := min_eq_left (le_of_not_ge hs')
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr (he ▸ hd₁)) hr hr₁
    rw [logPlus_eq_log_clip l s hl hs, logPlus_eq_log_clip l b hl (hb hl)]
    change Real.log (l/r)/2 - (d-r)/(2*s) ≤ Real.log (l/d)/2
    rw [show (d-r)/(2*s) = -((r-d)/s)/2 by ring]
    have hra : (r-d)/r = -((d-r)/r) := by ring
    rw [hra] at hsign
    linarith only [hlog, hratio, hsign]

theorem allocationRate_tangent (spectrum b : ι → ℝ) (s : ℝ)
    (hspectrum : ∀ i, 0 ≤ spectrum i) (hs : 0 < s) (hb₀ : ∀ i, 0 ≤ b i)
    (hb : ∀ i, 0 < spectrum i → 0 < b i) :
    levelRate spectrum s - ((∑ i, min (spectrum i) (b i))-waterFill spectrum s)/(2*s) ≤ allocationRate spectrum b := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ => coordinate_waterFill_tangent (spectrum i) s (b i) (hspectrum i) hs (hb₀ i) (hb i))
  simpa only [Finset.sum_sub_distrib, ← Finset.sum_div, levelRate, allocationRate, waterFill] using h

theorem levelRate_support (spectrum : ι → ℝ) {s t : ℝ}
    (hspectrum : ∀ i, 0 ≤ spectrum i) (hs : 0 < s) (ht : 0 < t) :
    levelRate spectrum s - (waterFill spectrum t-waterFill spectrum s)/(2*s) ≤ levelRate spectrum t :=
  allocationRate_tangent spectrum (fun _ => t) s hspectrum hs (fun _ => ht.le) (fun _ _ => ht)

theorem allocationRate_minimized_by_waterLevel (spectrum b : ι → ℝ) (s : ℝ)
    (hspectrum : ∀ i, 0 ≤ spectrum i) (hs : 0 < s) (hb₀ : ∀ i, 0 ≤ b i)
    (hb : ∀ i, 0 < spectrum i → 0 < b i) (hbudget : (∑ i, b i) ≤ waterFill spectrum s) :
    levelRate spectrum s ≤ allocationRate spectrum b := by
  have hclip : (∑ i, min (spectrum i) (b i)) ≤ waterFill spectrum s :=
    (Finset.sum_le_sum fun i _ => min_le_right (spectrum i) (b i)).trans hbudget
  have h0 : ((∑ i, min (spectrum i) (b i))-waterFill spectrum s)/(2*s) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hclip) (by positivity)
  have h1 : levelRate spectrum s ≤ levelRate spectrum s -
      ((∑ i, min (spectrum i) (b i))-waterFill spectrum s)/(2*s) := by linarith only [h0]
  exact h1.trans (allocationRate_tangent spectrum b s hspectrum hs hb₀ hb)


end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
