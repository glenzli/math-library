import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

namespace MathLibrary.ComplexAnalysis

open Complex Metric Set Filter Function InnerProductSpace MeasureTheory
open scoped Topology Interval

noncomputable section

/-- Math Workspace anchor: h-9b94ebf6c0d619c4 -/
def poissonAngleKernel (z : ℂ) (t : ℝ) : ℝ :=
  (1-‖z‖^2)/‖Complex.exp ((t:ℂ)*I)-z‖^2

/-- Math Workspace anchor: h-9b94ebf6c0d619c4 -/
def poissonAnalyticKernel (z : ℂ) (t : ℝ) : ℂ :=
  (Complex.exp ((t:ℂ)*I)+z)/(Complex.exp ((t:ℂ)*I)-z)

private theorem poisson_den {z : ℂ} (hz : ‖z‖<1) (t : ℝ) :
    Complex.exp ((t:ℂ)*I)-z ≠ 0 := by
  intro h
  have h' : Complex.exp ((t:ℂ)*I)=z := sub_eq_zero.mp h
  have hnorm := congrArg norm h'
  rw [Complex.norm_exp_ofReal_mul_I] at hnorm
  linarith

private theorem poisson_den_lower {z : ℂ} {r : ℝ} (hz : ‖z‖≤r) (t : ℝ) :
    1-r ≤ ‖Complex.exp ((t:ℂ)*I)-z‖ := by
  calc
    1-r ≤ 1-‖z‖ := by linarith
    _ = ‖Complex.exp ((t:ℂ)*I)‖-‖z‖ := by rw [Complex.norm_exp_ofReal_mul_I]
    _ ≤ ‖Complex.exp ((t:ℂ)*I)-z‖ := norm_sub_norm_le _ _

/-- Math Workspace anchor: h-9b94ebf6c0d619c4 -/
theorem poissonAngleKernel_positive {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (t : ℝ) :
    0 < poissonAngleKernel z t := by
  have hn := mem_ball_zero_iff.mp hz
  have h := (sq_lt_sq₀ (norm_nonneg _) (zero_le_one : (0:ℝ)≤1)).mpr hn
  unfold poissonAngleKernel
  exact div_pos (sub_pos.mpr (by simpa only [one_pow] using h))
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (poisson_den hn t)))

private theorem poissonAngleKernel_eq_standard (z : ℂ) (t : ℝ) :
    poissonAngleKernel z t=poissonKernel 0 z (circleMap 0 1 t) := by
  simp [poissonAngleKernel,poissonKernel,circleMap_zero,Complex.norm_exp_ofReal_mul_I]

/-- Math Workspace anchor: h-9b94ebf6c0d619c4 -/
theorem poissonAngleKernel_re (z : ℂ) (t : ℝ) :
    poissonAngleKernel z t=(poissonAnalyticKernel z t).re := by
  rw [poissonAngleKernel_eq_standard,poissonKernel_eq_re_herglotzRieszKernel]
  simp [herglotzRieszKernel,poissonAnalyticKernel,circleMap_zero]

/-- Math Workspace anchor: h-9b94ebf6c0d619c4 -/
theorem poissonAngleKernel_mass {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    (2*Real.pi)⁻¹ * (∫ t in -Real.pi..Real.pi, poissonAngleKernel z t)=1 := by
  have h : HarmonicContOnCl (fun _ : ℂ => (1:ℝ)) (ball 0 1) := harmonicContOnCl_const
  have hm := h.circleAverage_poissonKernel_smul hz
  have heq : poissonKernel 0 z • (fun _ : ℂ => (1:ℝ)) = poissonKernel 0 z := by
    ext x
    simp [smul_eq_mul]
  have hshift : Real.circleAverage (poissonKernel 0 z) 0 1 = 1 := by rwa [heq] at hm
  rw [Real.circleAverage_eq_integral_add (-Real.pi)] at hshift
  rw [intervalIntegral.integral_comp_add_right (fun t => poissonKernel 0 z (circleMap 0 1 t)) (-Real.pi)] at hshift
  have he : 2*Real.pi+(-Real.pi)=Real.pi := by ring
  rw [zero_add,he] at hshift
  simpa only [smul_eq_mul,poissonAngleKernel_eq_standard] using hshift

private theorem poissonAnalyticKernel_continuous_angle {z : ℂ} (hz : ‖z‖<1) :
    Continuous (poissonAnalyticKernel z) := by
  unfold poissonAnalyticKernel
  apply Continuous.div (by fun_prop) (by fun_prop)
  exact poisson_den hz

private def poissonAnalyticDerivative (z : ℂ) (t : ℝ) : ℂ :=
  2*Complex.exp ((t:ℂ)*I)/(Complex.exp ((t:ℂ)*I)-z)^2

private theorem poissonAnalyticDerivative_continuous_angle {z : ℂ} (hz : ‖z‖<1) :
    Continuous (poissonAnalyticDerivative z) := by
  unfold poissonAnalyticDerivative
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t
  exact pow_ne_zero _ (poisson_den hz t)

/-- Math Workspace anchor: h-9b94ebf6c0d619c4 -/
theorem poissonAnalyticKernel_hasDerivAt {z : ℂ} (hz : ‖z‖<1) (t : ℝ) :
    HasDerivAt (fun w => poissonAnalyticKernel w t)
      (2*Complex.exp ((t:ℂ)*I)/(Complex.exp ((t:ℂ)*I)-z)^2) z := by
  let ξ := Complex.exp ((t:ℂ)*I)
  have h := ((hasDerivAt_id z).const_add ξ).div
    ((hasDerivAt_const z ξ).sub (hasDerivAt_id z)) (poisson_den hz t)
  convert h using 1
  change 2*ξ/(ξ-z)^2 = (1*(ξ-id z)-(ξ+id z)*(0-1))/(ξ-id z)^2
  simp only [id_eq]
  ring

private theorem poissonAnalyticDerivative_bound {z : ℂ} {r : ℝ}
    (hz : ‖z‖≤r) (hr : r<1) (t : ℝ) :
    ‖poissonAnalyticDerivative z t‖ ≤ 2/(1-r)^2 := by
  have hp : 0 < 1-r := by linarith
  have hd := poisson_den_lower hz t
  have hsq : (1-r)^2 ≤ ‖Complex.exp ((t:ℂ)*I)-z‖^2 :=
    (sq_le_sq₀ hp.le (norm_nonneg _)).mpr hd
  unfold poissonAnalyticDerivative
  rw [norm_div,norm_mul,norm_pow,Complex.norm_exp_ofReal_mul_I,mul_one]
  norm_num only [Complex.norm_ofNat]
  exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp) hsq

/-- Math Workspace anchor: h-9b94ebf6c0d619c4 -/
def poissonAnalyticIntegral (G : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in -Real.pi..Real.pi, poissonAnalyticKernel z t*(G t:ℂ)

/-- Math Workspace anchor: h-9b94ebf6c0d619c4 -/
def poissonAngleIntegral (G : ℝ → ℝ) (z : ℂ) : ℝ :=
  (2*Real.pi)⁻¹*(∫ t in -Real.pi..Real.pi, poissonAngleKernel z t*G t)

private theorem poisson_data_complex_integrable {G : ℝ → ℝ}
    (hG : IntervalIntegrable G volume (-Real.pi) Real.pi) :
    IntervalIntegrable (fun t => (G t:ℂ)) volume (-Real.pi) Real.pi := by
  apply hG.mono_fun
  · exact Complex.continuous_ofReal.comp_aestronglyMeasurable hG.def'.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by simp [Complex.norm_real]

private theorem poisson_analytic_integrand {G : ℝ → ℝ}
    (hG : IntervalIntegrable G volume (-Real.pi) Real.pi)
    {z : ℂ} (hz : ‖z‖<1) :
    IntervalIntegrable (fun t => poissonAnalyticKernel z t*(G t:ℂ)) volume (-Real.pi) Real.pi :=
  (poisson_data_complex_integrable hG).continuousOn_mul (poissonAnalyticKernel_continuous_angle hz).continuousOn

private theorem poisson_derivative_integrand {G : ℝ → ℝ}
    (hG : IntervalIntegrable G volume (-Real.pi) Real.pi)
    {z : ℂ} (hz : ‖z‖<1) :
    IntervalIntegrable (fun t => poissonAnalyticDerivative z t*(G t:ℂ)) volume (-Real.pi) Real.pi :=
  (poisson_data_complex_integrable hG).continuousOn_mul (poissonAnalyticDerivative_continuous_angle hz).continuousOn

/-- Math Workspace anchor: h-9b94ebf6c0d619c4 -/
theorem poissonAnalyticIntegral_differentiable {G : ℝ → ℝ}
    (hG : IntervalIntegrable G volume (-Real.pi) Real.pi) :
    DifferentiableOn ℂ (poissonAnalyticIntegral G) (ball 0 1) := by
  intro z hz
  have hn := mem_ball_zero_iff.mp hz
  let r : ℝ := (‖z‖+1)/2
  have hzr : ‖z‖<r := by dsimp [r]; linarith
  have hr : r<1 := by dsimp [r]; linarith
  have hzmem : z ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr hzr
  have hs : ball (0:ℂ) r ∈ 𝓝 z := isOpen_ball.mem_nhds hzmem
  have hnorm {w : ℂ} (hw : w ∈ ball (0:ℂ) r) : ‖w‖<1 :=
    (mem_ball_zero_iff.mp hw).trans hr
  apply DifferentiableAt.differentiableWithinAt
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w t => poissonAnalyticKernel w t*(G t:ℂ))
    (F' := fun w t => poissonAnalyticDerivative w t*(G t:ℂ))
    (bound := fun t => (2/(1-r)^2)*‖G t‖)
    hs ?_ (poisson_analytic_integrand hG hn) (poisson_derivative_integrand hG hn).def'.aestronglyMeasurable
    ?_ (hG.norm.const_mul _) ?_).2.differentiableAt
  · filter_upwards [hs] with w hw
    exact (poisson_analytic_integrand hG (hnorm hw)).def'.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t _ w hw => by
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right
        (poissonAnalyticDerivative_bound (mem_ball_zero_iff.mp hw).le hr t) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun t _ w hw => by
      exact (poissonAnalyticKernel_hasDerivAt (hnorm hw) t).mul_const (G t:ℂ)

/-- Math Workspace anchor: h-9b94ebf6c0d619c4 -/
theorem poissonAngleIntegral_re {G : ℝ → ℝ}
    (hG : IntervalIntegrable G volume (-Real.pi) Real.pi) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    poissonAngleIntegral G z=(2*Real.pi)⁻¹*(poissonAnalyticIntegral G z).re := by
  unfold poissonAngleIntegral poissonAnalyticIntegral
  have hi := poisson_analytic_integrand hG (mem_ball_zero_iff.mp hz)
  change (2*Real.pi)⁻¹ * (∫ t in -Real.pi..Real.pi, poissonAngleKernel z t*G t) =
    (2*Real.pi)⁻¹ * Complex.reCLM (∫ t in -Real.pi..Real.pi, poissonAnalyticKernel z t*(G t:ℂ))
  rw [← Complex.reCLM.intervalIntegral_comp_comm hi]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change poissonAngleKernel z t * G t = (poissonAnalyticKernel z t * (G t:ℂ)).re
  rw [poissonAngleKernel_re]
  simp [Complex.mul_re]

/-- Math Workspace anchor: h-9b94ebf6c0d619c4 -/
theorem poissonAngleIntegral_harmonic {G : ℝ → ℝ}
    (hG : IntervalIntegrable G volume (-Real.pi) Real.pi) :
    HarmonicOnNhd (poissonAngleIntegral G) (ball (0:ℂ) 1) := by
  have hA := (poissonAnalyticIntegral_differentiable hG).analyticOnNhd isOpen_ball
  have hH : HarmonicOnNhd (fun z => (poissonAnalyticIntegral G z).re) (ball (0:ℂ) 1) :=
    fun z hz => (hA z hz).harmonicAt_re
  have hS := hH.const_smul (c := (2*Real.pi)⁻¹)
  intro z hz
  have he : poissonAngleIntegral G =ᶠ[𝓝 z] ((2*Real.pi)⁻¹:ℝ) • fun w => (poissonAnalyticIntegral G w).re := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact poissonAngleIntegral_re hG hw
  exact (harmonicAt_congr_nhds he).mpr (hS z hz)

end
end MathLibrary.ComplexAnalysis
