import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.WithDensity

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- If a family of measures recovers a measure on each measurable set,
it also recovers its nonnegative integral. Each set evaluation only needs
to be almost everywhere measurable for the outer measure. -/
private theorem lintegral_lintegral_eq_of_set_evaluations
    (μ : Measure X) (ν : Measure Y) (κ : Y → Measure X)
    (hMeas : ∀ t : Set X, MeasurableSet t → AEMeasurable (fun y => κ y t) ν)
    (hEval : ∀ t : Set X, MeasurableSet t → μ t = ∫⁻ y, κ y t ∂ν)
    {w : X → ℝ≥0∞} (hw : Measurable w) :
    AEMeasurable (fun y => ∫⁻ x, w x ∂κ y) ν ∧
      (∫⁻ x, w x ∂μ) = ∫⁻ y, ∫⁻ x, w x ∂κ y ∂ν := by
  refine Measurable.ennreal_induction (motive := fun w =>
    AEMeasurable (fun y => ∫⁻ x, w x ∂κ y) ν ∧
      (∫⁻ x, w x ∂μ) = ∫⁻ y, ∫⁻ x, w x ∂κ y ∂ν) ?_ ?_ ?_ hw
  · intro c t ht
    simp_rw [lintegral_indicator_const ht]
    refine ⟨aemeasurable_const.mul (hMeas t ht), ?_⟩
    rw [lintegral_const_mul'' c (hMeas t ht), hEval t ht]
  · intro u v _ hu _ hU hV
    have hAdd : (fun y => ∫⁻ x, (u + v) x ∂κ y) =
        fun y => (∫⁻ x, u x ∂κ y) + (∫⁻ x, v x ∂κ y) :=
      funext fun y => lintegral_add_left hu v
    rw [hAdd]
    refine ⟨hU.1.add hV.1, ?_⟩
    simp only [Pi.add_apply]
    rw [lintegral_add_left hu v, hU.2, hV.2, lintegral_add_left' hU.1]
  · intro u hu hMono hU
    have hMonoOuter (y : Y) : Monotone (fun n => ∫⁻ x, u n x ∂κ y) :=
      fun _ _ hij => lintegral_mono (hMono hij)
    have hSup : (fun y => ∫⁻ x, ⨆ n, u n x ∂κ y) =
        fun y => ⨆ n, ∫⁻ x, u n x ∂κ y :=
      funext fun y => lintegral_iSup hu hMono
    rw [hSup]
    refine ⟨AEMeasurable.iSup (fun n => (hU n).1), ?_⟩
    rw [lintegral_iSup hu hMono,
      lintegral_iSup' (fun n => (hU n).1) (Filter.Eventually.of_forall hMonoOuter)]
    exact iSup_congr fun n => (hU n).2

/-- The area formula for every measurable slice of a set implies the
weighted formula, with the sum taken over the actual fibers. Almost
everywhere measurability of the slice counts suffices. -/
theorem weighted_area_formula_of_unweighted
    [MeasurableSingletonClass X] {μ : Measure X} {ν : Measure Y}
    {f : X → Y} {s : Set X} {J w : X → ℝ≥0∞}
    (hJ : AEMeasurable J (μ.restrict s)) (hw : Measurable w)
    (hFiber : ∀ y : Y, MeasurableSet {x ∈ s | f x = y})
    (hCount : ∀ t : Set X, MeasurableSet t →
      AEMeasurable (fun y => ({x ∈ s ∩ t | f x = y}).encard.toENNReal) ν)
    (hArea : ∀ t : Set X, MeasurableSet t →
      (∫⁻ x in s ∩ t, J x ∂μ) = ∫⁻ y, ({x ∈ s ∩ t | f x = y}).encard.toENNReal ∂ν) :
    AEMeasurable (fun y => ∑' x : {x ∈ s | f x = y}, w x) ν ∧
      (∫⁻ x in s, w x * J x ∂μ) =
        ∫⁻ y, ∑' x : {x ∈ s | f x = y}, w x ∂ν := by
  let ρ : Measure X := (μ.restrict s).withDensity J
  let κ (y : Y) : Measure X := Measure.count.restrict {x ∈ s | f x = y}
  have hκ (t : Set X) (ht : MeasurableSet t) (y : Y) :
      κ y t = ({x ∈ s ∩ t | f x = y}).encard.toENNReal := by
    have hSet : t ∩ {x ∈ s | f x = y} = {x ∈ s ∩ t | f x = y} := by
      ext x
      simp only [mem_inter_iff, mem_setOf_eq]
      tauto
    change Measure.count.restrict {x ∈ s | f x = y} t = _
    rw [Measure.restrict_apply ht, Measure.count_apply (ht.inter (hFiber y)), hSet]
  have hMeas (t : Set X) (ht : MeasurableSet t) : AEMeasurable (fun y => κ y t) ν := by
    simp_rw [hκ t ht]
    exact hCount t ht
  have hEval (t : Set X) (ht : MeasurableSet t) : ρ t = ∫⁻ y, κ y t ∂ν := by
    simp_rw [ρ, hκ t ht, withDensity_apply _ ht, Measure.restrict_restrict ht, inter_comm t s]
    exact hArea t ht
  obtain ⟨hWeightedMeas, hWeighted⟩ :=
    lintegral_lintegral_eq_of_set_evaluations ρ ν κ hMeas hEval hw
  have hSum (y : Y) : (∫⁻ x, w x ∂κ y) = ∑' x : {x ∈ s | f x = y}, w x := by
    change (∫⁻ x in {x ∈ s | f x = y}, w x ∂Measure.count) = _
    rw [← lintegral_indicator (hFiber y), lintegral_count, ← tsum_subtype]
  refine ⟨hWeightedMeas.congr (Filter.Eventually.of_forall hSum), ?_⟩
  calc
    (∫⁻ x in s, w x * J x ∂μ) = ∫⁻ x, w x ∂ρ := by
      simpa only [ρ, Pi.mul_apply, mul_comm] using
        (lintegral_withDensity_eq_lintegral_mul₀ hJ hw.aemeasurable).symm
    _ = ∫⁻ y, ∫⁻ x, w x ∂κ y ∂ν := hWeighted
    _ = ∫⁻ y, ∑' x : {x ∈ s | f x = y}, w x ∂ν := lintegral_congr hSum

end

end MathLibrary.Analysis
