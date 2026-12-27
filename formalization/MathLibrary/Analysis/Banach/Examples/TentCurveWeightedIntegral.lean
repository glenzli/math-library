import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.Analysis.TentCurveWeightedIntegral

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

/-- The tent curve on the parameter interval `[0, 2]`. -/
def tent (t : ℝ) : ℝ := 1 - |t - 1|

private theorem tent_eq_left {t : ℝ} (ht : t ≤ 1) : tent t = t := by
  rw [tent, abs_of_nonpos (sub_nonpos.mpr ht)]
  linarith

private theorem tent_eq_right {t : ℝ} (ht : 1 ≤ t) : tent t = 2 - t := by
  rw [tent, abs_of_nonneg (sub_nonneg.mpr ht)]
  linarith

/-- On the strict left half the actual scalar derivative is one. -/
theorem hasDerivAt_left {t : ℝ} (ht : t < 1) : HasDerivAt tent 1 t := by
  apply (hasDerivAt_id' t).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact tent_eq_left (show s < 1 from hs).le

/-- On the strict right half the actual scalar derivative is minus one. -/
theorem hasDerivAt_right {t : ℝ} (ht : 1 < t) : HasDerivAt tent (-1) t := by
  apply ((hasDerivAt_id' t).const_sub (2 : ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact tent_eq_right (show 1 < s from hs).le

/-- The derivative has absolute value one almost everywhere. -/
theorem ae_abs_deriv_eq_one : ∀ᵐ t : ℝ ∂volume, |deriv tent t| = 1 := by
  have hOff : ∀ᵐ t : ℝ ∂volume, t ∉ ({1} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (by simp)
  filter_upwards [hOff] with t ht
  rcases lt_or_gt_of_ne (show t ≠ 1 from ht) with hLeft | hRight
  · rw [(hasDerivAt_left hLeft).deriv, abs_one]
  · rw [(hasDerivAt_right hRight).deriv, abs_neg, abs_one]

/-- The incoming traversal of a band in `(0, 1)` is the band itself. -/
theorem left_preimage {A : Set ℝ} (hA : A ⊆ Ioo 0 1) :
    Icc 0 1 ∩ (tent ⁻¹' A) = A := by
  ext t
  constructor
  · rintro ⟨ht, hValue⟩
    simpa only [mem_preimage, tent_eq_left ht.2] using hValue
  · intro ht
    have hTime := hA ht
    refine ⟨⟨hTime.1.le, hTime.2.le⟩, ?_⟩
    simpa only [mem_preimage, tent_eq_left hTime.2.le] using ht

/-- The returning traversal of the band is its reflected preimage. -/
theorem right_preimage {A : Set ℝ} (hA : A ⊆ Ioo 0 1) :
    Icc 1 2 ∩ (tent ⁻¹' A) = (fun t : ℝ => 2 - t) ⁻¹' A := by
  ext t
  constructor
  · rintro ⟨ht, hValue⟩
    simpa only [mem_preimage, tent_eq_right ht.1] using hValue
  · intro ht
    have hTime : 2 - t ∈ Ioo (0 : ℝ) 1 := hA ht
    have hLeft : 1 ≤ t := by linarith [hTime.2]
    have hRight : t ≤ 2 := by linarith [hTime.1]
    refine ⟨⟨hLeft, hRight⟩, ?_⟩
    simpa only [mem_preimage, tent_eq_right hLeft] using ht

/-- The parameter preimage is the union of the two traversals. -/
theorem preimage_eq_union {A : Set ℝ} (hA : A ⊆ Ioo 0 1) :
    Icc 0 2 ∩ (tent ⁻¹' A) = A ∪ (fun t : ℝ => 2 - t) ⁻¹' A := by
  rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num),
    union_inter_distrib_right, left_preimage hA, right_preimage hA]

private theorem disjoint_traversals {A : Set ℝ} (hA : A ⊆ Ioo 0 1) :
    Disjoint A ((fun t : ℝ => 2 - t) ⁻¹' A) := by
  refine Set.disjoint_left.mpr ?_
  intro t hLeft hRight
  have hReflected : 2 - t ∈ Ioo (0 : ℝ) 1 := hA hRight
  linarith [(hA hLeft).2, hReflected.2]

private theorem volume_reflection_preimage {A : Set ℝ} (hA : MeasurableSet A) :
    volume ((fun t : ℝ => 2 - t) ⁻¹' A) = volume A := by
  have hReflection : MeasurePreserving (fun t : ℝ => 2 - t) volume volume :=
    volume.measurePreserving_sub_left (2 : ℝ)
  rw [← Measure.map_apply hReflection.measurable hA, hReflection.map_eq]

/-- Each level strictly between zero and one has exactly the two indicated parameters. -/
theorem interior_fiber {y : ℝ} (hy : y ∈ Ioo 0 1) :
    {t ∈ Icc 0 2 | tent t = y} = {y, 2 - y} := by
  have hBand := preimage_eq_union (singleton_subset_iff.mpr hy)
  have hReflection : ((fun t : ℝ => 2 - t) ⁻¹' {y}) = {2 - y} := by
    ext t
    simp only [mem_preimage, mem_singleton_iff]
    constructor <;> intro he <;> linarith
  change Icc 0 2 ∩ (tent ⁻¹' ({y} : Set ℝ)) = {y, 2 - y}
  rw [hBand, hReflection, singleton_union]

/-- Each interior level has parameter multiplicity two. -/
theorem interior_fiber_encard {y : ℝ} (hy : y ∈ Ioo 0 1) :
    ({t ∈ Icc 0 2 | tent t = y}).encard = 2 := by
  rw [interior_fiber hy]
  exact encard_pair (by linarith [hy.2] : y ≠ 2 - y)

private theorem lintegral_abs_deriv_eq_volume (S : Set ℝ) :
    (∫⁻ t in S, ENNReal.ofReal |deriv tent t|) = volume S := by
  have hOne : (fun t => ENNReal.ofReal |deriv tent t|) =ᵐ[volume.restrict S] (fun _ => 1) := by
    filter_upwards [ae_restrict_of_ae ae_abs_deriv_eq_one] with t ht
    rw [ht, ENNReal.ofReal_one]
  exact (lintegral_congr_ae hOne).trans (setLIntegral_one S)

/-- The incoming traversal contributes exactly the measure of the band.

Math Workspace anchor: h-58bbfe30e52fe3b3
-/
theorem left_weighted_integral {A : Set ℝ} (hA : A ⊆ Ioo 0 1) :
    (∫⁻ t in Icc 0 1 ∩ (tent ⁻¹' A), ENNReal.ofReal |deriv tent t|) = volume A := by
  rw [left_preimage hA]
  exact lintegral_abs_deriv_eq_volume A

/-- The reflected traversal also contributes exactly the measure of the band.

Math Workspace anchor: h-58bbfe30e52fe3b3
-/
theorem right_weighted_integral {A : Set ℝ} (hMeasurable : MeasurableSet A) (hA : A ⊆ Ioo 0 1) :
    (∫⁻ t in Icc 1 2 ∩ (tent ⁻¹' A), ENNReal.ofReal |deriv tent t|) = volume A := by
  rw [right_preimage hA, lintegral_abs_deriv_eq_volume]
  exact volume_reflection_preimage hMeasurable

/-- For a Borel band in `(0, 1)`, its weighted travel along the full tent curve is twice its measure.

Math Workspace anchor: h-58bbfe30e52fe3b3
-/
theorem weighted_integral_eq_twice_volume {A : Set ℝ} (hMeasurable : MeasurableSet A)
    (hA : A ⊆ Ioo 0 1) :
    (∫⁻ t in Icc 0 2 ∩ (tent ⁻¹' A), ENNReal.ofReal |deriv tent t|) = 2 * volume A := by
  have hIcc : Icc (0 : ℝ) 2 = Icc 0 1 ∪ Icc 1 2 :=
    (Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)).symm
  rw [hIcc, union_inter_distrib_right]
  have hDisjoint : Disjoint (Icc 0 1 ∩ (tent ⁻¹' A)) (Icc 1 2 ∩ (tent ⁻¹' A)) := by
    rw [left_preimage hA, right_preimage hA]
    exact disjoint_traversals hA
  have hRightMeasurable : MeasurableSet (Icc 1 2 ∩ (tent ⁻¹' A)) := by
    rw [right_preimage hA]
    exact hMeasurable.preimage (measurable_const.sub measurable_id)
  rw [lintegral_union hRightMeasurable hDisjoint, left_weighted_integral hA,
    right_weighted_integral hMeasurable hA, two_mul]

/-- The ordinary occupation measure of a band also counts the two traversals. -/
theorem volume_occupation_eq_twice_volume {A : Set ℝ} (hMeasurable : MeasurableSet A)
    (hA : A ⊆ Ioo 0 1) : volume (Icc 0 2 ∩ (tent ⁻¹' A)) = 2 * volume A := by
  rw [preimage_eq_union hA, measure_union (disjoint_traversals hA)
    (hMeasurable.preimage (measurable_const.sub measurable_id)), volume_reflection_preimage hMeasurable,
    two_mul]

/-- A null band has zero weighted travel and zero ordinary occupation time for the tent curve.

Math Workspace anchor: h-58bbfe30e52fe3b3
-/
theorem null_band {A : Set ℝ} (hMeasurable : MeasurableSet A) (hA : A ⊆ Ioo 0 1)
    (hNull : volume A = 0) :
    (∫⁻ t in Icc 0 2 ∩ (tent ⁻¹' A), ENNReal.ofReal |deriv tent t|) = 0 ∧
      volume (Icc 0 2 ∩ (tent ⁻¹' A)) = 0 := by
  rw [weighted_integral_eq_twice_volume hMeasurable hA,
    volume_occupation_eq_twice_volume hMeasurable hA, hNull, mul_zero]
  exact ⟨rfl, rfl⟩

/-- A constant curve occupying one null height for two time units has zero weighted travel. -/
theorem constant_curve_null_height :
    let f : ℝ → ℝ := fun _ => 1 / 2
    let A : Set ℝ := {1 / 2}
    volume A = 0 ∧
      (∫⁻ t in Icc 0 2 ∩ (f ⁻¹' A), ENNReal.ofReal |deriv f t|) = 0 ∧
      volume (Icc 0 2 ∩ (f ⁻¹' A)) = 2 := by
  dsimp only
  have hPreimage : (fun _ : ℝ => (1 / 2 : ℝ)) ⁻¹' {(1 / 2 : ℝ)} = univ := by ext; simp
  rw [hPreimage, inter_univ, Real.volume_Icc]
  norm_num

end
end MathLibrary.Analysis.TentCurveWeightedIntegral
