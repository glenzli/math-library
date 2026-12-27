import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ENNReal

private theorem ae_deriv_eq_zero_of_injOn_null_image {g : ℝ → ℝ} {A : Set ℝ}
    (hA : MeasurableSet A) (hInj : InjOn g A) (hNull : volume (g '' A) = 0) :
    ∀ᵐ y ∂volume.restrict A, deriv g y = 0 := by
  let S := A ∩ {y | deriv g y ≠ 0}
  have hS : MeasurableSet S :=
    hA.inter (measurableSet_eq_fun (measurable_deriv g) measurable_const).compl
  have hDeriv : ∀ y ∈ S, HasDerivWithinAt g (deriv g y) S y :=
    fun _ hy ↦ (differentiableAt_of_deriv_ne_zero hy.2).hasDerivAt.hasDerivWithinAt
  have hMeasure : volume (g '' S) = 0 := measure_mono_null (image_mono inter_subset_left) hNull
  have hJac := lintegral_image_eq_lintegral_abs_deriv_mul hS hDeriv
    (hInj.mono inter_subset_left) (fun _ ↦ 1)
  have hInt : (∫⁻ y in S, ENNReal.ofReal |deriv g y|) = 0 := by
    simpa only [lintegral_const, one_mul, mul_one, Measure.restrict_apply_univ, hMeasure] using hJac.symm
  have hMeas : Measurable (fun y ↦ ENNReal.ofReal |deriv g y|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_deriv g))
  have hZero := (lintegral_eq_zero_iff hMeas).mp hInt
  have hFalse : ∀ᵐ y ∂volume.restrict S, False := by
    filter_upwards [hZero, ae_restrict_mem hS] with y hy hyS
    have hv : |deriv g y| ≤ 0 := ENNReal.ofReal_eq_zero.mp hy
    exact hyS.2 (abs_eq_zero.mp (le_antisymm hv (abs_nonneg _)))
  have hSNull : volume S = 0 := by
    rw [ae_iff] at hFalse
    simpa using hFalse
  rw [ae_restrict_iff' hA, ae_iff]
  simpa only [Classical.not_imp] using hSNull

/-- When the forward derivative is positive almost everywhere, the inverse derivative
vanishes almost everywhere outside the image of the interior positive-derivative set. -/
theorem ae_deriv_interval_inverse_eq_zero_off_positive_image
    {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : MonotoneOn f (Icc a b)) (hGMap : MapsTo g (Icc c d) (Icc a b))
    (hRight : LeftInvOn f g (Icc c d))
    (hAE : ∀ᵐ x ∂volume.restrict (Icc a b), 0 < deriv f x) :
    ∀ᵐ y ∂volume.restrict (Icc c d \ f '' {x ∈ Ioo a b | 0 < deriv f x}), deriv g y = 0 := by
  let G := {x ∈ Ioo a b | 0 < deriv f x}
  let A := Icc c d \ f '' G
  have hGMeas : MeasurableSet G :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (measurable_deriv f))
  have hGM : G ⊆ Icc a b := fun _ hx ↦ Ioo_subset_Icc_self hx.1
  have hAMeas : MeasurableSet A := measurableSet_Icc.diff (hGMeas.image_of_monotoneOn (hf.mono hGM))
  have hIooAE : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ Ioo a b := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hGAE : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ G := hIooAE.and hAE
  have hGNull : volume (Icc a b \ G) = 0 := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hGAE
    simpa only [Classical.not_imp] using hGAE
  have hImage : g '' A ⊆ Icc a b \ G := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hGMap hy.1, ?_⟩
    intro hyg
    exact hy.2 ⟨g y, hyg, hRight hy.1⟩
  have hInj : InjOn g A := hRight.injOn.mono diff_subset
  exact ae_deriv_eq_zero_of_injOn_null_image hAMeas hInj (measure_mono_null hImage hGNull)

/-- Off the image of the forward positive-derivative region, the ordinary inverse derivative
exists and equals zero almost everywhere.

Math Workspace anchor: h-34cc8271d54232f1
-/
theorem ae_hasDerivAt_interval_inverse_zero_off_positive_image
    {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : MonotoneOn f (Icc a b)) (hGMap : MapsTo g (Icc c d) (Icc a b))
    (hRight : LeftInvOn f g (Icc c d))
    (hAE : ∀ᵐ x ∂volume.restrict (Icc a b), 0 < deriv f x) :
    ∀ᵐ y ∂volume.restrict (Icc c d \ f '' {x ∈ Ioo a b | 0 < deriv f x}), HasDerivAt g 0 y := by
  have hMono : MonotoneOn g (Icc c d) := by
    intro y hy z hz hyz
    rcases hyz.eq_or_lt with rfl | hlt
    · exact le_rfl
    · by_contra! h
      have hOrder := hf (hGMap hz) (hGMap hy) h.le
      rw [hRight hz, hRight hy] at hOrder
      exact (not_le_of_gt hlt) hOrder
  have hIooAE : ∀ᵐ y ∂volume.restrict (Icc c d), y ∈ Ioo c d := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hDiff : ∀ᵐ y ∂volume.restrict (Icc c d), DifferentiableAt ℝ g y := by
    filter_upwards [hMono.ae_differentiableWithinAt measurableSet_Icc, hIooAE] with y hD hy
    exact hD.differentiableAt (Icc_mem_nhds hy.1 hy.2)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset diff_subset hDiff,
    ae_deriv_interval_inverse_eq_zero_off_positive_image hf hGMap hRight hAE] with y hD hy
  rw [← hy]
  exact hD.hasDerivAt

end MathLibrary.Analysis
