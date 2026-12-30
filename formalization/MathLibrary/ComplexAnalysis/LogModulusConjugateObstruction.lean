import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace MathLibrary.ComplexAnalysis

open Complex Metric Set Filter Function InnerProductSpace MeasureTheory
open scoped Topology

noncomputable section

/-- Math Workspace anchor: h-da5420a4119d2146 -/
def puncturedUnitDisk : Set ℂ := ball 0 1 \ {0}

/-- Math Workspace anchor: h-da5420a4119d2146 -/
def logModulus (z : ℂ) : ℝ := Real.log ‖z‖

private theorem puncturedUnitDisk_open : IsOpen puncturedUnitDisk :=
  isOpen_ball.sdiff isClosed_singleton

private theorem puncturedUnitDisk_ne_zero {z : ℂ} (hz : z ∈ puncturedUnitDisk) : z ≠ 0 := by
  exact fun he => hz.2 (by simp [he])

/-- Math Workspace anchor: h-da5420a4119d2146 -/
theorem logModulus_harmonic : HarmonicOnNhd logModulus puncturedUnitDisk := by
  intro z hz
  exact (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm (puncturedUnitDisk_ne_zero hz)

/-- Math Workspace anchor: h-da5420a4119d2146 -/
theorem logModulus_local_conjugate {a : ℂ} {R : ℝ}
    (h : ball a R ⊆ puncturedUnitDisk) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball a R) ∧ EqOn (fun z => (F z).re) logModulus (ball a R) :=
  (logModulus_harmonic.mono h).exists_analyticOnNhd_ball_re_eq

/-- Math Workspace anchor: h-da5420a4119d2146 -/
theorem logModulus_conjugate_deriv {F : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F puncturedUnitDisk)
    (hr : EqOn (fun z => (F z).re) logModulus puncturedUnitDisk)
    {z : ℂ} (hz : z ∈ puncturedUnitDisk) :
    HasDerivAt F z⁻¹ z := by
  let G : ℂ → ℂ := fun w => Complex.exp (F w)/w
  have hd : DifferentiableOn ℂ G puncturedUnitDisk :=
    hf.cexp.div differentiableOn_id (fun _ hw => puncturedUnitDisk_ne_zero hw)
  have hn : ∀ w ∈ puncturedUnitDisk, ‖G w‖=1 := by
    intro w hw
    change ‖Complex.exp (F w) / w‖=1
    have hreal : (F w).re = logModulus w := hr hw
    rw [norm_div,Complex.norm_exp,hreal,logModulus,Real.exp_log (norm_pos_iff.mpr (puncturedUnitDisk_ne_zero hw)),
      div_self (norm_ne_zero_iff.mpr (puncturedUnitDisk_ne_zero hw))]
  have hmax : IsLocalMax (norm ∘ G) z := by
    filter_upwards [puncturedUnitDisk_open.mem_nhds hz] with w hw
    change ‖G w‖ ≤ ‖G z‖
    rw [hn w hw,hn z hz]
  have hl := Complex.eventually_eq_of_isLocalMax_norm
    (hd.eventually_differentiableAt (puncturedUnitDisk_open.mem_nhds hz)) hmax
  have hE : (fun w => Complex.exp (F w)) =ᶠ[𝓝 z] fun w => G z*w := by
    filter_upwards [hl,puncturedUnitDisk_open.mem_nhds hz] with w hw hmem
    exact (div_eq_iff (puncturedUnitDisk_ne_zero hmem)).mp hw
  have hE' : HasDerivAt (fun w => Complex.exp (F w)) (G z) z := by
    have h := ((hasDerivAt_id z).const_mul (G z)).congr_of_eventuallyEq hE
    simpa only [mul_one] using h
  have hF := (hf.differentiableAt (puncturedUnitDisk_open.mem_nhds hz)).hasDerivAt
  have hc : Complex.exp (F z)*deriv F z=G z := hF.cexp.deriv.symm.trans hE'.deriv
  have he : deriv F z=z⁻¹ := by
    apply mul_left_cancel₀ (Complex.exp_ne_zero (F z))
    rw [hc]
    rfl
  rwa [he] at hF

/-- Math Workspace anchor: h-da5420a4119d2146 -/
theorem logModulus_conjugate_circle_deriv {F : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F puncturedUnitDisk)
    (hr : EqOn (fun z => (F z).re) logModulus puncturedUnitDisk)
    {r : ℝ} (hrp : 0 < r) (hrt : r < 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (F (circleMap 0 r s)).im) 1 t := by
  have hmem : circleMap 0 r t ∈ puncturedUnitDisk := by
    refine ⟨?_,?_⟩
    · apply mem_ball_zero_iff.mpr
      rw [norm_circleMap_zero,abs_of_pos hrp]; exact hrt
    · simp only [mem_singleton_iff]
      exact circleMap_ne_center hrp.ne'
  have hF := logModulus_conjugate_deriv hf hr hmem
  have hC := hF.complexToReal_fderiv.comp_hasDerivAt t (hasDerivAt_circleMap 0 r t)
  have hCI : HasDerivAt (F ∘ circleMap 0 r) I t := by
    convert hC using 1
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,smul_eq_mul]
    field_simp [puncturedUnitDisk_ne_zero hmem]
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hCI
  simpa only [Complex.imCLM_apply,Complex.I_im,Function.comp_apply] using h

/-- Math Workspace anchor: h-da5420a4119d2146 -/
theorem logModulus_conjugate_circular_increment {F : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F puncturedUnitDisk)
    (hr : EqOn (fun z => (F z).re) logModulus puncturedUnitDisk)
    {r : ℝ} (hrp : 0 < r) (hrt : r < 1) :
    (F (circleMap 0 r (2*Real.pi))).im-(F (circleMap 0 r 0)).im=2*Real.pi := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 2*Real.pi)
    (f := fun t : ℝ => (F (circleMap 0 r t)).im) (f' := fun _ : ℝ => (1:ℝ))
    (fun t _ => logModulus_conjugate_circle_deriv hf hr hrp hrt t)
    (continuous_const.intervalIntegrable _ _)
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using h.symm

/-- Math Workspace anchor: h-da5420a4119d2146 -/
theorem logModulus_no_global_analytic_real_part :
    ¬∃ F : ℂ → ℂ, DifferentiableOn ℂ F puncturedUnitDisk ∧
      EqOn (fun z => (F z).re) logModulus puncturedUnitDisk := by
  rintro ⟨F,hf,hr⟩
  have h := logModulus_conjugate_circular_increment hf hr (r := 1/2) (by norm_num) (by norm_num)
  have hperiod : circleMap 0 (1/2:ℝ) (2*Real.pi)=circleMap 0 (1/2:ℝ) 0 := by
    simpa only [zero_add] using periodic_circleMap (0:ℂ) (1/2:ℝ) 0
  rw [hperiod,sub_self] at h
  linarith [Real.pi_pos]

/-- Math Workspace anchor: h-da5420a4119d2146 -/
theorem logModulus_no_global_conjugate :
    ¬∃ v : ℂ → ℝ, DifferentiableOn ℂ (fun z => (logModulus z:ℂ)+(v z:ℂ)*I) puncturedUnitDisk := by
  rintro ⟨v,hv⟩
  apply logModulus_no_global_analytic_real_part
  refine ⟨_,hv,?_⟩
  intro z _
  simp

end
end MathLibrary.ComplexAnalysis
