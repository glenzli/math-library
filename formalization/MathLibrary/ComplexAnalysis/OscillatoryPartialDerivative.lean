import Mathlib.Analysis.Complex.RealDeriv
import MathLibrary.Analysis.DarbouxOscillation.OscillatoryDerivative

/-! # Real differentiability with a discontinuous partial derivative in Exercise 1.4 -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Set
open MathLibrary.Analysis
open scoped Asymptotics Topology

/-- The function in Exercise 1.4, using the existing real oscillatory kernel. -/
noncomputable def oscillatoryPerturbation (z : ℂ) : ℂ := z + (oscillatoryKernel ‖z‖ : ℂ)

@[simp] theorem oscillatoryPerturbation_zero : oscillatoryPerturbation 0 = 0 := by
  simp [oscillatoryPerturbation]

/-- Math Workspace anchor: h-351fbfb28fe1cb31
The complex function has the source formula, including its zero value. -/
theorem oscillatoryPerturbation_eq (z : ℂ) :
    oscillatoryPerturbation z = z + (↑(‖z‖ ^ 2 * Real.sin (1 / ‖z‖)) : ℂ) := by
  simp [oscillatoryPerturbation, oscillatoryKernel, one_div]

/-- Math Workspace anchor: h-351fbfb28fe1cb31
The quadratic bound on the real remainder gives complex derivative one at zero. -/
theorem oscillatoryPerturbation_hasDerivAt_zero : HasDerivAt oscillatoryPerturbation 1 0 := by
  have hsmall : (fun z : ℂ => (oscillatoryKernel ‖z‖ : ℂ)) =o[𝓝 0] fun z => z := by
    refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Complex.norm_real, Real.norm_eq_abs, oscillatoryKernel, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      ‖z‖ ^ 2 * |Real.sin ‖z‖⁻¹| ≤ ‖z‖ ^ 2 :=
        mul_le_of_le_one_right (sq_nonneg _) (Real.abs_sin_le_one _)
      _ = ‖z‖ * ‖z‖ := pow_two _
      _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simpa only [zero_add, oscillatoryPerturbation, norm_zero, oscillatoryKernel_zero, Complex.ofReal_zero,
    sub_zero, smul_eq_mul, mul_one, add_sub_cancel_left] using hsmall

/-- Math Workspace anchor: h-351fbfb28fe1cb31
As maps on the real plane, the components have the coordinate projections as their derivatives. -/
theorem oscillatoryPerturbation_components_hasFDerivAt :
    HasFDerivAt (fun z : ℂ => (oscillatoryPerturbation z).re) reCLM 0 ∧
      HasFDerivAt (fun z : ℂ => (oscillatoryPerturbation z).im) imCLM 0 := by
  have hr : HasFDerivAt oscillatoryPerturbation (1 : ℂ →L[ℝ] ℂ) 0 := by
    simpa using oscillatoryPerturbation_hasDerivAt_zero.complexToReal_fderiv
  exact ⟨by simpa [Function.comp_def] using reCLM.hasFDerivAt.comp 0 hr,
         by simpa [Function.comp_def] using imCLM.hasFDerivAt.comp 0 hr⟩

/-- The `x` partial of the real part at the point `z.re + i z.im`. -/
noncomputable def oscillatoryPerturbation_partialX (z : ℂ) : ℝ :=
  deriv (fun x : ℝ => (oscillatoryPerturbation ⟨x, z.im⟩).re) z.re

private theorem oscillatoryPerturbation_real_axis_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (oscillatoryPerturbation (t : ℂ)).re)
      (1 + deriv oscillatoryKernel x) x := by
  have hd := (hasDerivAt_id x).add (differentiable_oscillatoryKernel x).hasDerivAt
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  have ht' : 0 < t := ht
  simp [oscillatoryPerturbation, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht']

/-- Math Workspace anchor: h-351fbfb28fe1cb31
The exact formula for the partial derivative on the positive real axis. -/
theorem oscillatoryPerturbation_partialX_positive {x : ℝ} (hx : 0 < x) :
    oscillatoryPerturbation_partialX (x : ℂ) = 1 + 2 * x * Real.sin x⁻¹ - Real.cos x⁻¹ := by
  change deriv (fun t : ℝ => (oscillatoryPerturbation (t : ℂ)).re) x = _
  rw [(oscillatoryPerturbation_real_axis_hasDerivAt hx).deriv,
    (hasDerivAt_oscillatoryKernel_of_ne_zero hx.ne').deriv]
  ring

/-- Math Workspace anchor: h-351fbfb28fe1cb31
The partial derivative equals one at the origin. -/
@[simp] theorem oscillatoryPerturbation_partialX_zero : oscillatoryPerturbation_partialX 0 = 1 :=
  oscillatoryPerturbation_hasDerivAt_zero.real_of_complex.deriv

/-- Math Workspace anchor: h-351fbfb28fe1cb31
The partial derivative vanishes at the source's points `1/(2π(n+1))` on the real axis. -/
theorem oscillatoryPerturbation_partialX_evenNode (n : ℕ) :
    oscillatoryPerturbation_partialX (evenOscillationNode n : ℂ) = 0 := by
  change deriv (fun t : ℝ => (oscillatoryPerturbation (t : ℂ)).re) (evenOscillationNode n) = 0
  rw [(oscillatoryPerturbation_real_axis_hasDerivAt (evenOscillationNode_pos n)).deriv,
    deriv_oscillatoryKernel_evenNode n]
  norm_num

/-- Math Workspace anchor: h-351fbfb28fe1cb31
The partial derivative in Exercise 1.4 is not continuous at the origin. -/
theorem not_continuousAt_oscillatoryPerturbation_partialX :
    ¬ ContinuousAt oscillatoryPerturbation_partialX 0 := by
  intro hcont
  have hseq : Tendsto (fun n : ℕ => (evenOscillationNode n : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp tendsto_evenOscillationNode_zero
  have hlim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, oscillatoryPerturbation_partialX_evenNode,
      oscillatoryPerturbation_partialX_zero] using hcont.tendsto.comp hseq
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

end MathLibrary.ComplexAnalysis
