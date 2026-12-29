import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.LipschitzCurveAreaMultiplicity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Length of an injective half-open parametrized curve -/

open MeasureTheory Set
open scoped ENNReal Interval

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

/-- The actual Hausdorff length of an injective half-open arc is its Euclidean speed integral. -/
theorem hausdorff_real_image_Ico_eq_integral_norm_deriv {n : ℕ} {a b : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hab : a < b)
    (hDiff : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hDeriv : ContinuousOn (deriv f) (Icc a b)) (hInj : InjOn f (Ico a b))
    (hImage : MeasurableSet (f '' Ico a b)) :
    (Measure.hausdorffMeasure 1).real (f '' Ico a b) = ∫ x in a..b, ‖deriv f x‖ := by
  let g : Icc a b → EuclideanSpace ℝ (Fin n) := fun x => f x.val
  obtain ⟨z, _, hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hDeriv.norm
  have hLipOn : LipschitzOnWith ‖deriv f z‖₊ f (Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnnorm_deriv_le hDiff (fun _ hx => hMax hx)
  have hLip : LipschitzWith ‖deriv f z‖₊ g := hLipOn.to_restrict
  have hAt {x : ℝ} (hx : x ∈ Ico a b) : closedCurveSpeed hab.le g x = ‖deriv f x‖ := by
    have hEq : EqOn (IccExtend hab.le g) f (Icc a b) := fun u hu => IccExtend_of_mem hab.le g hu
    have hX := Ico_subset_Icc_self hx
    rw [closedCurveSpeed, derivWithin_congr hEq (hEq hX),
      (hDiff x hX).derivWithin (uniqueDiffOn_Icc hab x hX)]
  have hFibers (y : EuclideanSpace ℝ (Fin n)) :
      (closedCurveFiber g (Ico a b) y).encard.toENNReal =
        (f '' Ico a b).indicator (fun _ => (1 : ℝ≥0∞)) y := by
    by_cases hy : y ∈ f '' Ico a b
    · obtain ⟨x, hx, rfl⟩ := hy
      let u : Icc a b := ⟨x, Ico_subset_Icc_self hx⟩
      have hOne : closedCurveFiber g (Ico a b) (f x) = {u} := by
        ext w
        constructor
        · rintro ⟨hW, hValue⟩
          exact mem_singleton_iff.mpr (Subtype.ext (hInj hW hx hValue))
        · rintro rfl
          exact ⟨hx, rfl⟩
      simp [hOne, indicator_of_mem (mem_image_of_mem f hx)]
    · have hEmpty : closedCurveFiber g (Ico a b) y = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun w hw => hy ?_
        exact ⟨w.val, hw.1, hw.2⟩
      simp [hEmpty, indicator_of_notMem hy]
  have hArea := lipschitz_curve_area_formula_Icc_real hab.le hLip
    measurableSet_Ico Ico_subset_Icc_self
  have hMeasure :
      (∫⁻ y, (f '' Ico a b).indicator (fun _ => 1) y ∂(Measure.hausdorffMeasure 1)) =
        (Measure.hausdorffMeasure 1) (f '' Ico a b) := by
    simpa only [Pi.one_apply] using (lintegral_indicator_one (μ := Measure.hausdorffMeasure 1) hImage)
  rw [show (fun y => (closedCurveFiber g (Ico a b) y).encard.toENNReal) = _ from funext hFibers,
    hMeasure] at hArea
  have hAe : closedCurveSpeed hab.le g =ᵐ[volume.restrict (Ico a b)] (fun x => ‖deriv f x‖) :=
    (ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall fun x hx => hAt hx)
  rw [integral_congr_ae hAe,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le] at hArea
  exact hArea.symm

end MathLibrary.GeometricMeasureTheory
