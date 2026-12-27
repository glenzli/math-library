import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Topology.Order.LeftRightNhds

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped NNReal Topology

/-- A scalar derivative is zero a.e. on each fixed level set. On the complement
of the countable right-isolated points of the fiber, its secants along the
fiber force the derivative to be zero. -/
theorem ae_deriv_eq_zero_on_scalar_fiber (f : ℝ → ℝ) (y : ℝ) :
    ∀ᵐ x ∂volume, f x = y → deriv f x = 0 := by
  let fiber := f ⁻¹' {y}
  let isolated := {x ∈ fiber | 𝓝[fiber ∩ Ioi x] x = ⊥}
  have hCountable : isolated.Countable := countable_setOf_isolated_right_within
  filter_upwards [hCountable.ae_notMem volume] with x hx
  intro hValue
  by_cases hDiff : DifferentiableAt ℝ f x
  · have hxFiber : x ∈ fiber := hValue
    haveI hNontrivial : NeBot (𝓝[fiber ∩ Ioi x] x) :=
      ⟨fun h => hx ⟨hxFiber, h⟩⟩
    have hRestrict : 𝓝[fiber ∩ Ioi x] x ≤ 𝓝[≠] x := by
      apply nhdsWithin_mono
      intro z hz
      exact (show x < z from hz.2).ne'
    have hSlope := hDiff.hasDerivAt.tendsto_slope.mono_left hRestrict
    have hZero : Tendsto (slope f x) (𝓝[fiber ∩ Ioi x] x) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hzValue : f z = y := hz.1
      rw [slope_def_field, hzValue, hValue, sub_self, zero_div]
    exact tendsto_nhds_unique hSlope hZero
  · exact deriv_zero_of_not_differentiableAt hDiff

/-- Clipping a real absolutely continuous function to `[c,d]` preserves
absolute continuity. Its absolute derivative is the original absolute derivative
on the strict interior of the target band and is zero outside it a.e. -/
theorem real_clip_absolutelyContinuous_and_ae_abs_deriv {f : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c < d) (hf : AbsolutelyContinuousOnInterval f a b) :
    let C (t : ℝ) := max c (min d (f t))
    AbsolutelyContinuousOnInterval C a b ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        |deriv C t| = (f ⁻¹' Ioo c d).indicator (fun s => |deriv f s|) t := by
  let C (t : ℝ) := max c (min d (f t))
  change AbsolutelyContinuousOnInterval C a b ∧
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      |deriv C t| = (f ⁻¹' Ioo c d).indicator (fun s => |deriv f s|) t
  constructor
  · have hClip : LipschitzWith 1 (fun z : ℝ => max c (min d z)) :=
      ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).const_min d).const_max c
    rw [absolutelyContinuousOnInterval_iff] at hf ⊢
    intro ε hε
    obtain ⟨δ, hδ, hShort⟩ := hf ε hε
    refine ⟨δ, hδ, fun E hE hLength => ?_⟩
    apply (Finset.sum_le_sum ?_).trans_lt (hShort E hE hLength)
    intro i _
    simpa only [C, NNReal.coe_one, one_mul] using
      hClip.dist_le_mul (f (E.2 i).1) (f (E.2 i).2)
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall ?_
    intro t ht
    by_cases hInside : t ∈ f ⁻¹' Ioo c d
    · have htBand : f t ∈ Ioo c d := hInside
      have hSourceNhds : uIcc a b ∈ 𝓝 t := by
        rw [uIcc_of_le hab]
        exact Icc_mem_nhds ht.1 ht.2
      have hCont : ContinuousAt f t := hf.continuousOn.continuousAt hSourceNhds
      have hEq : C =ᶠ[𝓝 t] f := by
        filter_upwards [hCont.tendsto.eventually (Ioo_mem_nhds htBand.1 htBand.2)] with s hs
        change f s ∈ Ioo c d at hs
        change max c (min d (f s)) = f s
        rw [min_eq_right hs.2.le, max_eq_right hs.1.le]
      rw [hEq.deriv_eq, indicator_of_mem hInside]
    · rw [indicator_of_notMem hInside]
      have hOutside : f t ≤ c ∨ d ≤ f t := by
        rcases le_or_gt (f t) c with hLow | hHigh
        · exact Or.inl hLow
        · exact Or.inr (le_of_not_gt fun h => hInside ⟨hHigh, h⟩)
      rcases hOutside with hLow | hHigh
      · have hAt : C t = c := max_eq_left ((min_le_right d (f t)).trans hLow)
        have hMin : IsLocalMin C t := by
          refine Filter.Eventually.of_forall fun s => ?_
          rw [hAt]
          exact le_max_left c (min d (f s))
        rw [hMin.deriv_eq_zero, abs_zero]
      · have hAt : C t = d := by
          change max c (min d (f t)) = d
          rw [min_eq_left hHigh, max_eq_right hcd.le]
        have hMax : IsLocalMax C t := by
          refine Filter.Eventually.of_forall fun s => ?_
          rw [hAt]
          exact max_le hcd.le (min_le_left d (f s))
        rw [hMax.deriv_eq_zero, abs_zero]

end MathLibrary.Analysis
