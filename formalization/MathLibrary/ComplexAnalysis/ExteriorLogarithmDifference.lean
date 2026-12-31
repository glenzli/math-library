import MathLibrary.ComplexAnalysis.AnalyticContinuationGerms
import MathLibrary.ComplexAnalysis.DiskCauchyFormula
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Normed.Module.Connected

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology

/-- Math Workspace anchor: h-705e487a43e39d91 -/
def exteriorLogDomain : Set ℂ := {z | 2<‖z‖}

/-- Math Workspace anchor: h-705e487a43e39d91 -/
noncomputable def shiftedPrincipalLog (a : ℝ) (z : ℂ) : ℂ := log (z-(a:ℂ))

/-- Math Workspace anchor: h-705e487a43e39d91 -/
noncomputable def exteriorLogFactor (a : ℝ) (z : ℂ) : ℂ := log (1-(a:ℂ)/z)

/-- Math Workspace anchor: h-705e487a43e39d91 -/
noncomputable def exteriorLogDifference (z : ℂ) : ℂ :=
  exteriorLogFactor 1 z-exteriorLogFactor (-1) z

private theorem exterior_open : IsOpen exteriorLogDomain := isOpen_lt continuous_const continuous_norm
private theorem three_exterior : (3:ℂ)∈exteriorLogDomain := by
  change 2<‖(3:ℂ)‖
  norm_num

private theorem exterior_ne_zero {z : ℂ} (hz : z∈exteriorLogDomain) : z≠0 := by
  intro h
  have hh : 2<‖z‖ := hz
  simp [h] at hh
  linarith

private theorem exterior_ne_shift {a : ℝ} (ha : |a|≤1) {z : ℂ} (hz : z∈exteriorLogDomain) : z-(a:ℂ)≠0 := by
  intro h
  have hs := sub_eq_zero.mp h
  have hh : 2<‖z‖ := hz
  rw [hs,norm_real,Real.norm_eq_abs] at hh
  linarith

private theorem shifted_slit_near_three {a : ℝ} (ha : |a|≤1) :
    ∀ᶠ z : ℂ in 𝓝 3,z-(a:ℂ)∈slitPlane := by
  have h : (3:ℂ)-(a:ℂ)∈slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simp
    linarith [(abs_le.mp ha).2]
  exact (continuous_id.sub continuous_const).continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds h)

private theorem shifted_deriv_near_three {a : ℝ} (ha : |a|≤1) :
    deriv (shiftedPrincipalLog a) =ᶠ[𝓝 (3:ℂ)] fun z=>(z-(a:ℂ))⁻¹ := by
  filter_upwards [shifted_slit_near_three ha] with z hz
  have hd := (hasDerivAt_log hz).comp z ((hasDerivAt_id z).sub_const (a:ℂ))
  simpa [shiftedPrincipalLog,Function.comp_def] using hd.deriv

/-- Math Workspace anchor: h-705e487a43e39d91 -/
theorem shifted_normalized_log_germ {a : ℝ} (ha : |a|≤1) :
    IsHolomorphicGermAt exteriorLogDomain 3 (shiftedPrincipalLog a : Germ (𝓝 (3:ℂ)) ℂ) ∧
    shiftedPrincipalLog a 3=(Real.log (3-a):ℂ) ∧
    (fun z=>exp (shiftedPrincipalLog a z))=ᶠ[𝓝 (3:ℂ)] fun z=>z-(a:ℂ) := by
  let V := exteriorLogDomain∩{z|z-(a:ℂ)∈slitPlane}
  have ho : IsOpen V := exterior_open.inter (isOpen_slitPlane.preimage (continuous_id.sub continuous_const))
  have hthree : (3:ℂ)∈V := ⟨three_exterior,(shifted_slit_near_three ha).self_of_nhds⟩
  refine ⟨⟨V,shiftedPrincipalLog a,ho,hthree,inter_subset_left,?_,rfl⟩,?_,?_⟩
  · intro z hz
    exact ((differentiableAt_log hz.2).comp z (differentiableAt_id.sub_const _)).differentiableWithinAt
  · unfold shiftedPrincipalLog
    rw [show (3:ℂ)-(a:ℂ)=((3-a:ℝ):ℂ) by push_cast; ring]
    exact (ofReal_log (by linarith [(abs_le.mp ha).2] : 0≤3-a)).symm
  · filter_upwards [ho.mem_nhds hthree] with z hz
    exact exp_log (slitPlane_ne_zero hz.2)

/-- Math Workspace anchor: h-705e487a43e39d91 -/
theorem shifted_log_no_global_extension {a : ℝ} (ha : |a|≤1) :
    ¬ ∃ F : ℂ→ℂ, DifferentiableOn ℂ F exteriorLogDomain ∧
      (F : Germ (𝓝 (3:ℂ)) ℂ)=(shiftedPrincipalLog a : Germ (𝓝 (3:ℂ)) ℂ) := by
  rintro ⟨F,hF,hgerm⟩
  let S := sphere (0:ℂ) 3
  have hS : S⊆exteriorLogDomain := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    change 2<‖z‖
    linarith
  have hS3 : (3:ℂ)∈S := by
    simp [S]
  have hrank : 1<Module.rank ℝ ℂ := by
    rw [←Module.finrank_eq_rank,Complex.finrank_real_complex]
    norm_num
  have hpre := isPreconnected_sphere hrank (0:ℂ) 3
  have hr : DifferentiableOn ℂ (fun z : ℂ=>(z-(a:ℂ))⁻¹) exteriorLogDomain :=
    (differentiableOn_id.sub_const _).inv (fun z hz=>exterior_ne_shift ha hz)
  have heq := (Germ.coe_eq.mp hgerm).deriv.trans (shifted_deriv_near_three ha)
  have he : EqOn (deriv F) (fun z : ℂ=>(z-(a:ℂ))⁻¹) S :=
    (((hF.deriv exterior_open).analyticOnNhd exterior_open).mono hS).eqOn_of_preconnected_of_eventuallyEq
      ((hr.analyticOnNhd exterior_open).mono hS) hpre hS3 heq
  have hγ := isPiecewiseC1CurveOn_of_contDiffOn Real.two_pi_pos
    (contDiff_circleMap 0 3).contDiffOn
  have hγS : MapsTo (circleMap 0 3) (Icc 0 (2*Real.pi)) S := by
    intro t _
    rw [show S=sphere (0:ℂ) 3 from rfl,mem_sphere_zero_iff_norm,norm_circleMap_zero]
    norm_num
  have hclosed : IsClosedComplexCurveOn (circleMap 0 3) 0 (2*Real.pi) := by
    simpa only [zero_add] using ((periodic_circleMap 0 3) 0).symm
  have hz := complexLineIntegral_eq_zero_of_closed_primitive hγ hclosed hγS
    (hr.continuousOn.mono hS) (fun z hz=>by
      have hh : deriv F z=(z-(a:ℂ))⁻¹ := he hz
      rw [←hh]
      exact (hF.differentiableAt (exterior_open.mem_nhds (hS hz))).hasDerivAt)
  have ha3 : (a:ℂ)∈ball (0:ℂ) 3 := by
    rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs]
    linarith
  rw [complexLineIntegral_circleMap_eq,circleIntegral.integral_sub_inv_of_mem_ball ha3] at hz
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero hz

private theorem exterior_factor_slit {a : ℝ} (ha : |a|≤1) {z : ℂ} (hz : z∈exteriorLogDomain) :
    1-(a:ℂ)/z ∈ slitPlane := by
  have hzn : 2<‖z‖ := hz
  have hp : ‖(a:ℂ)/z‖<1 := by
    rw [norm_div,norm_real,Real.norm_eq_abs,div_lt_one (by linarith)]
    linarith
  apply mem_slitPlane_iff.mpr
  left
  simp only [sub_re,one_re]
  have h := (le_abs_self (((a:ℂ)/z).re)).trans (abs_re_le_norm _)
  linarith

/-- Math Workspace anchor: h-705e487a43e39d91 -/
theorem exterior_log_factor_holomorphic {a : ℝ} (ha : |a|≤1) :
    DifferentiableOn ℂ (exteriorLogFactor a) exteriorLogDomain := by
  intro z hz
  have hd : DifferentiableAt ℂ (fun z : ℂ=>1-(a:ℂ)/z) z :=
    (differentiableAt_const (1:ℂ)).sub ((differentiableAt_const (a:ℂ)).div differentiableAt_id (exterior_ne_zero hz))
  exact ((differentiableAt_log (exterior_factor_slit ha hz)).comp z hd).differentiableWithinAt

private theorem log_factor_near_three {a : ℝ} (ha : |a|≤1) :
    shiftedPrincipalLog a =ᶠ[𝓝 (3:ℂ)] fun z=>log z+exteriorLogFactor a z := by
  have hlog : ContinuousAt log (3:ℂ) :=
    (differentiableAt_log (by simp)).continuousAt
  have hfac := ((exterior_log_factor_holomorphic ha).differentiableAt (exterior_open.mem_nhds three_exterior)).continuousAt
  have hsum : ContinuousAt (fun z : ℂ=>(log z+exteriorLogFactor a z).im) 3 :=
    continuous_im.continuousAt.comp (hlog.add hfac)
  have him : (log (3:ℂ)+exteriorLogFactor a 3).im=0 := by
    have hp : 0≤1-a/3 := by linarith [(abs_le.mp ha).2]
    have h3 : (3:ℂ)=((3:ℝ):ℂ) := by norm_num
    have harg : (1:ℂ)-(a:ℂ)/3=((1-a/3:ℝ):ℂ) := by push_cast; norm_num
    have hlog3 : (log (3:ℂ)).im=0 := by
      rw [h3,←ofReal_log (by norm_num : (0:ℝ)≤3)]
      rfl
    rw [exteriorLogFactor,harg,←ofReal_log hp,add_im,hlog3,ofReal_im,add_zero]
  have hnear : ∀ᶠ z : ℂ in 𝓝 3, (log z+exteriorLogFactor a z).im∈Ioo (-Real.pi) Real.pi :=
    hsum.eventually_mem (isOpen_Ioo.mem_nhds (by rw [him]; exact ⟨by linarith [Real.pi_pos],Real.pi_pos⟩))
  filter_upwards [hnear,exterior_open.mem_nhds three_exterior] with z hzn hz
  have hz0 := exterior_ne_zero hz
  change log (z-(a:ℂ))=log z+log (1-(a:ℂ)/z)
  apply exp_inj_of_neg_pi_lt_of_le_pi (neg_pi_lt_log_im _) (log_im_le_pi _) hzn.1 hzn.2.le
  change exp (log (z-(a:ℂ)))=exp (log z+log (1-(a:ℂ)/z))
  rw [exp_add,exp_log (exterior_ne_shift ha hz),
    exp_log hz0,exp_log (slitPlane_ne_zero (exterior_factor_slit ha hz))]
  field_simp

/-- Math Workspace anchor: h-705e487a43e39d91 -/
theorem exterior_log_difference_extension :
    DifferentiableOn ℂ exteriorLogDifference exteriorLogDomain ∧
    (exteriorLogDifference : Germ (𝓝 (3:ℂ)) ℂ)=
      ((fun z=>shiftedPrincipalLog 1 z-shiftedPrincipalLog (-1) z) : Germ (𝓝 (3:ℂ)) ℂ) ∧
    ∀ z∈exteriorLogDomain, exp (exteriorLogDifference z)=(z-1)/(z+1) := by
  have hpos : |(1:ℝ)|≤1 := by norm_num
  have hneg : |(-1:ℝ)|≤1 := by norm_num
  refine ⟨(exterior_log_factor_holomorphic hpos).sub (exterior_log_factor_holomorphic hneg),?_,?_⟩
  · apply Germ.coe_eq.mpr
    filter_upwards [log_factor_near_three hpos,log_factor_near_three hneg] with z hp hn
    change exteriorLogFactor 1 z-exteriorLogFactor (-1) z=_
    rw [hp,hn]
    ring
  · intro z hz
    have hz0 := exterior_ne_zero hz
    have hn := exterior_ne_shift hneg hz
    rw [exteriorLogDifference,exteriorLogFactor,exteriorLogFactor,exp_sub,
      exp_log (slitPlane_ne_zero (exterior_factor_slit hpos hz)),
      exp_log (slitPlane_ne_zero (exterior_factor_slit hneg hz))]
    have hp : z+1≠0 := by simpa using hn
    have hq : 1-((-1:ℝ):ℂ)/z≠0 := slitPlane_ne_zero (exterior_factor_slit hneg hz)
    push_cast at hq ⊢
    field_simp [hz0,hp,hq]
    ring

end MathLibrary.ComplexAnalysis
