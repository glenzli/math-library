import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

namespace MathLibrary.Analysis

open Filter Set
open scoped NNReal Topology

def cubicSubLinear (x : ℝ) : ℝ := x ^ 3 - x

theorem hasDerivAt_cubicSubLinear (x : ℝ) : HasDerivAt cubicSubLinear (3 * x ^ 2 - 1) x := by
  have h := ((hasDerivAt_id x).pow 3).sub (hasDerivAt_id x)
  simpa [cubicSubLinear] using h

theorem cubicSubLinear_eq_zero_iff (x : ℝ) : cubicSubLinear x = 0 ↔ x = -1 ∨ x = 0 ∨ x = 1 := by
  have hFactor : cubicSubLinear x = x * (x - 1) * (x + 1) := by
    unfold cubicSubLinear
    ring
  rw [hFactor, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inl (by linarith)
  · rintro (h | h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (by linarith))

/-- Math Workspace anchor: h-01505bed279c2424
-/
theorem absolutelyContinuousOnInterval_abs_cubicSubLinear :
    AbsolutelyContinuousOnInterval (fun x => |cubicSubLinear x|) (-2) 2 := by
  have hLip : LipschitzOnWith 11 cubicSubLinear (Icc (-2) 2) := by
    apply (convex_Icc (-2 : ℝ) 2).lipschitzOnWith_of_nnnorm_deriv_le
      (fun x _ => (hasDerivAt_cubicSubLinear x).differentiableAt)
    intro x hx
    rw [(hasDerivAt_cubicSubLinear x).deriv, ← NNReal.coe_le_coe]
    change |3 * x ^ 2 - 1| ≤ 11
    apply abs_le.mpr
    have hLeft : 0 ≤ x + 2 := by linarith [hx.1]
    have hRight : 0 ≤ 2 - x := by linarith [hx.2]
    have hProduct := mul_nonneg hLeft hRight
    exact ⟨by nlinarith [sq_nonneg x], by nlinarith [hProduct]⟩
  have hComp : LipschitzOnWith 11 (fun x => |cubicSubLinear x|) (Icc (-2) 2) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hDist := (lipschitzWith_one_norm (E := ℝ)).dist_le_mul (cubicSubLinear x) (cubicSubLinear y)
    rw [NNReal.coe_one, one_mul] at hDist
    simp only [Real.norm_eq_abs] at hDist
    exact hDist.trans (hLip.dist_le_mul x hx y hy)
  exact LipschitzOnWith.absolutelyContinuousOnInterval
    (by simpa only [uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] using hComp)

/-- Math Workspace anchor: h-01505bed279c2424
-/
theorem hasDerivAt_abs_cubicSubLinear {x : ℝ} (hx : cubicSubLinear x ≠ 0) :
    HasDerivAt (fun t => |cubicSubLinear t|) ((SignType.sign (cubicSubLinear x) : ℝ) * (3 * x ^ 2 - 1)) x :=
  (hasDerivAt_abs hx).comp x (hasDerivAt_cubicSubLinear x)

/-- Math Workspace anchor: h-01505bed279c2424
-/
theorem differentiableAt_abs_cubicSubLinear_iff (x : ℝ) :
    DifferentiableAt ℝ (fun t => |cubicSubLinear t|) x ↔ cubicSubLinear x ≠ 0 := by
  refine ⟨?_, fun h => (hasDerivAt_abs_cubicSubLinear h).differentiableAt⟩
  intro hd hx
  have hNZ : 3 * x ^ 2 - 1 ≠ 0 := by
    rcases (cubicSubLinear_eq_zero_iff x).mp hx with rfl | rfl | rfl <;> norm_num
  have hSmooth : ContDiff ℝ 1 cubicSubLinear := (contDiff_id.pow 3).sub contDiff_id
  have hs : HasStrictDerivAt cubicSubLinear (3 * x ^ 2 - 1) x :=
    hSmooth.contDiffAt.hasStrictDerivAt' (hasDerivAt_cubicSubLinear x) one_ne_zero
  let i := hs.localInverse cubicSubLinear (3 * x ^ 2 - 1) x hNZ
  have hix : i (cubicSubLinear x) = x := hs.eventually_left_inverse hNZ |>.self_of_nhds
  have hd₁ : DifferentiableAt ℝ (fun t => |cubicSubLinear t|) (i (cubicSubLinear x)) := by rwa [hix]
  have hdi : DifferentiableAt ℝ i (cubicSubLinear x) := (hs.to_localInverse hNZ).hasDerivAt.differentiableAt
  have hEq : (abs : ℝ → ℝ) =ᶠ[𝓝 (cubicSubLinear x)] (fun t => |cubicSubLinear t|) ∘ i :=
    (hs.eventually_right_inverse hNZ).mono (fun _ ht => (congrArg abs ht).symm)
  have hAbs := (hd₁.comp (cubicSubLinear x) hdi).congr_of_eventuallyEq hEq
  exact not_differentiableAt_abs_zero (hx ▸ hAbs)

end MathLibrary.Analysis
