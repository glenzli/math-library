import MathLibrary.Analysis.MonotoneComposition.MonotoneACSubstitution
import MathLibrary.Analysis.MonotoneComposition.IntegralIncrementAbsoluteContinuity

namespace MathLibrary.Analysis

open Set MeasureTheory
open scoped Interval

/-- An absolutely continuous nondecreasing inner map preserves absolute
continuity under composition, with the ordinary derivative chain rule
almost everywhere for the canonical real derivative representative.

Math Workspace anchor: h-ad07579b9b5603ea
-/
theorem absolutelyContinuousOnInterval_comp_hasDerivAt_ae_of_monotone
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hMono : MonotoneOn f (Icc a b))
    (hg : AbsolutelyContinuousOnInterval g (f a) (f b)) :
    AbsolutelyContinuousOnInterval (g ∘ f) a b ∧
      ∀ᵐ x ∂volume.restrict (Icc a b),
        HasDerivAt (g ∘ f) (deriv g (f x) * deriv f x) x := by
  let w : ℝ → ℝ := fun x => deriv g (f x) * deriv f x
  have hInt : IntervalIntegrable w volume a b :=
    (intervalIntegrable_comp_mul_deriv_and_integral_eq_of_monotone_absolutelyContinuousOnInterval
      hab hf hMono hg.intervalIntegrable_deriv).1
  apply absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_integral_increment hab hInt
  intro t ht
  have hSub : Icc a t ⊆ Icc a b := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
  have hACft : AbsolutelyContinuousOnInterval f a t :=
    hf.mono (by simpa only [uIcc_of_le ht.1, uIcc_of_le hab] using hSub)
  have hAt : f a ≤ f t := hMono ⟨le_rfl, hab⟩ ht ht.1
  have hTb : f t ≤ f b := hMono ht ⟨hab, le_rfl⟩ ht.2
  have hRange : Icc (f a) (f t) ⊆ Icc (f a) (f b) := fun _ hx => ⟨hx.1, hx.2.trans hTb⟩
  have hACgt : AbsolutelyContinuousOnInterval g (f a) (f t) :=
    hg.mono (by simpa only [uIcc_of_le hAt, uIcc_of_le (hAt.trans hTb)] using hRange)
  have hEq := (intervalIntegrable_comp_mul_deriv_and_integral_eq_of_monotone_absolutelyContinuousOnInterval
    ht.1 hACft (hMono.mono hSub) hACgt.intervalIntegrable_deriv).2
  exact hACgt.integral_deriv_eq_sub.symm.trans hEq.symm

end MathLibrary.Analysis
