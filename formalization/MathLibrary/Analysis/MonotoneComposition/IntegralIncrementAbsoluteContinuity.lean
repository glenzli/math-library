import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

namespace MathLibrary.Analysis

open Filter Set MeasureTheory
open scoped Interval Topology

/-- Reconstructing every increment by one integrable density gives absolute
continuity and the ordinary derivative almost everywhere on the interval. -/
theorem absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_integral_increment
    {f w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hInt : IntervalIntegrable w volume a b)
    (hRep : ∀ x ∈ Icc a b, f x - f a = ∫ t in a..x, w t) :
    AbsolutelyContinuousOnInterval f a b ∧
      ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt f (w x) x := by
  let F : ℝ → ℝ := fun x => ∫ t in a..x, w t
  have hPrimitive : AbsolutelyContinuousOnInterval F a b :=
    hInt.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  constructor
  · rw [absolutelyContinuousOnInterval_iff] at hPrimitive ⊢
    intro ε hε
    obtain ⟨δ, hδ, hClose⟩ := hPrimitive ε hε
    refine ⟨δ, hδ, ?_⟩
    intro S hS hδS
    have hSame :
        (∑ i ∈ Finset.range S.1, dist (f (S.2 i).1) (f (S.2 i).2)) =
          ∑ i ∈ Finset.range S.1, dist (F (S.2 i).1) (F (S.2 i).2) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hx, hy⟩ := hS.1 i hi
      rw [uIcc_of_le hab] at hx hy
      have hxEq : F (S.2 i).1 = f (S.2 i).1 - f a := (hRep _ hx).symm
      have hyEq : F (S.2 i).2 = f (S.2 i).2 - f a := (hRep _ hy).symm
      rw [hxEq, hyEq, dist_sub_right]
    rw [hSame]
    exact hClose S hS hδS
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hInt.ae_hasDerivAt_integral] with x hx hInner
    have hxU : x ∈ uIcc a b := by
      rw [uIcc_of_le hab]
      exact Ioo_subset_Icc_self hInner
    have hFd : HasDerivAt F (w x) x := hx hxU a left_mem_uIcc
    have hNear : f =ᶠ[𝓝 x] fun y => F y + f a := by
      filter_upwards [isOpen_Ioo.mem_nhds hInner] with y hy
      have hEq : f y - f a = F y := hRep y (Ioo_subset_Icc_self hy)
      linarith
    exact (hFd.add_const (f a)).congr_of_eventuallyEq hNear

end MathLibrary.Analysis
