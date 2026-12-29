import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Segment integration of the test forms used by transport currents -/

open MeasureTheory Set
open scoped Interval

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem continuous_segment_integrand {ω : E → E →L[ℝ] ℝ}
    (hω : Continuous ω) (x y : E) :
    Continuous (fun t : ℝ => ω (AffineMap.lineMap y x t) (x - y)) := by
  simp only [AffineMap.lineMap_apply_module']
  exact (hω.comp ((continuous_id.smul continuous_const).add continuous_const)).clm_apply
    continuous_const

/-- A continuous one-form is integrable along the segment between any two endpoints. -/
theorem compact_transport_segment_integrable {ω : E → E →L[ℝ] ℝ}
    (hω : Continuous ω) (x y : E) : CurveIntegrable ω (Path.segment y x) :=
  curveIntegrable_segment.mpr ((continuous_segment_integrand hω x y).intervalIntegrable 0 1)

/-- The integral of an exact one-form along the segment from `y` to `x`
is the corresponding difference of potential values. -/
theorem compact_transport_segment_action_boundary {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (x y : E) :
    curveIntegral (fderiv ℝ φ) (Path.segment y x) = φ x - φ y := by
  have hDeriv (t : ℝ) : HasDerivAt (fun u : ℝ => φ (AffineMap.lineMap y x u))
      (fderiv ℝ φ (AffineMap.lineMap y x t) (x - y)) t :=
    (hφ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      AffineMap.hasDerivAt_lineMap
  have hIntegrable := (continuous_segment_integrand
    (hφ.continuous_fderiv one_ne_zero) x y).intervalIntegrable (μ := volume) 0 1
  rw [curveIntegral_segment,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t) hIntegrable,
    AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero]

/-- A continuous one-form has a segment integral jointly continuous in both endpoints. -/
theorem compact_transport_segment_action_continuous {ω : E → E →L[ℝ] ℝ}
    (hω : Continuous ω) :
    Continuous (fun p : E × E => curveIntegral ω (Path.segment p.2 p.1)) := by
  have hLine : Continuous (fun q : (E × E) × ℝ =>
      AffineMap.lineMap q.1.2 q.1.1 q.2) := by
    simp only [AffineMap.lineMap_apply_module']
    exact (continuous_snd.smul (continuous_fst.fst.sub continuous_fst.snd)).add
      continuous_fst.snd
  have hIntegrand : Continuous (fun q : (E × E) × ℝ =>
      ω (AffineMap.lineMap q.1.2 q.1.1 q.2) (q.1.1 - q.1.2)) :=
    (hω.comp hLine).clm_apply (continuous_fst.fst.sub continuous_fst.snd)
  simp_rw [curveIntegral_segment]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (p : E × E) t => ω (AffineMap.lineMap p.2 p.1 t) (p.1 - p.2))
    hIntegrand 0 1

/-- A form vanishing on a segment has zero integral along it. -/
theorem compact_transport_segment_action_eq_zero_of_vanishes
    {ω : E → E →L[ℝ] ℝ} {x y : E} (h : ∀ z ∈ segment ℝ y x, ω z = 0) :
    curveIntegral ω (Path.segment y x) = 0 := by
  have hNorm := norm_curveIntegral_segment_le (ω := ω) (a := y) (b := x) (C := 0)
    (fun z hz => by rw [h z hz, norm_zero])
  exact norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using hNorm) (norm_nonneg _))

end MathLibrary.GeometricMeasureTheory
