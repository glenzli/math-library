import MathLibrary.ClassicalNumberTheory.FareyTailMoments
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MathLibrary.ClassicalNumberTheory

open Filter Set MeasureTheory
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual length-weighted measure, normalized by the mean. -/
noncomputable def fareyPositionMeasure (μ : Measure Ω) (G : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun ω => ENNReal.ofReal (G ω / ∫ a, G a ∂μ))

private theorem density_integrable (μ : Measure Ω) (G : Ω → ℝ) (hG : Integrable G μ) :
    Integrable (fun ω => G ω / ∫ a, G a ∂μ) μ := hG.div_const _

/-- Length weighting defines a genuine probability measure when the original
nonnegative random variable is integrable with positive expectation.
Math Workspace anchor: h-a5fc9db697c87463 -/
theorem farey_position_probability (μ : Measure Ω) (G : Ω → ℝ)
    (hG : Integrable G μ) (hn : 0≤ᵐ[μ] G) (hm : 0 < ∫ a, G a ∂μ) :
    IsProbabilityMeasure (fareyPositionMeasure μ G) := by
  constructor
  rw [fareyPositionMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (density_integrable μ G hG)]
  · rw [integral_div,div_self hm.ne',ENNReal.ofReal_one]
  · filter_upwards [hn] with ω hω
    exact div_nonneg hω hm.le

private theorem tail_shift (f : ℝ → ℝ) (t : ℝ) :
    (∫ u in Ioi (0:ℝ), f (u+t)) = ∫ u in Ioi t, f u := by
  calc
    _ = ∫ u, (Ioi (0:ℝ)).indicator (fun u => f (u+t)) u :=
      (integral_indicator measurableSet_Ioi).symm
    _ = ∫ u, (Ioi t).indicator f (u+t) := by
      apply integral_congr_ae
      filter_upwards [] with u
      by_cases hu : 0<u
      · rw [indicator_of_mem (show u∈Ioi (0:ℝ) from hu),indicator_of_mem (show u+t∈Ioi t by change t<u+t; linarith)]
      · rw [indicator_of_notMem (show u∉Ioi (0:ℝ) from hu),indicator_of_notMem (show u+t∉Ioi t by change ¬t<u+t; linarith)]
    _ = ∫ u, (Ioi t).indicator f u := integral_add_right_eq_self _ t
    _ = _ := integral_indicator measurableSet_Ioi

/-- The exact weighted tail identity derived from actual measure restriction
and the standard nonnegative layer-cake formula.
Math Workspace anchor: h-a5fc9db697c87463 -/
theorem farey_position_tail_identity (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → ℝ) (hG : Integrable G μ) (hMeas : Measurable G) (hn : 0≤ᵐ[μ] G)
    (hm : 0 < ∫ a, G a ∂μ) (t : ℝ) :
    fareyMomentTail (fareyPositionMeasure μ G) G t =
      (t*fareyMomentTail μ G t + ∫ u in Ioi t, fareyMomentTail μ G u) /
        (∫ a, G a ∂μ) := by
  let S : Set Ω := {ω | t<G ω}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hMeas
  have hGi : Integrable G (μ.restrict S) := hG.restrict
  have hsub : Integrable (fun ω => G ω-t) (μ.restrict S) := hGi.sub (integrable_const t)
  have hsubnn : 0≤ᵐ[μ.restrict S] fun ω => G ω-t := by
    filter_upwards [self_mem_ae_restrict hS] with ω hω
    exact sub_nonneg.mpr (le_of_lt hω)
  have hrest : (∫ ω in S, G ω-t ∂μ) = ∫ u in Ioi t, fareyMomentTail μ G u := by
    rw [hsub.integral_eq_integral_meas_lt hsubnn,←tail_shift (fareyMomentTail μ G) t]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu0 : 0<u := hu
    have hA : MeasurableSet {ω | u<G ω-t} :=
      measurableSet_lt measurable_const (hMeas.sub_const t)
    have he : {ω | u<G ω-t} ∩ S = {ω | u+t<G ω} := by
      ext ω
      simp only [S,mem_inter_iff,mem_setOf_eq]
      constructor <;> intro h
      · linarith [h.1]
      · exact ⟨by linarith,by linarith⟩
    change (μ.restrict S).real {ω | u<G ω-t} = fareyMomentTail μ G (u+t)
    rw [measureReal_def,Measure.restrict_apply hA,he,fareyMomentTail]
  have hsum : (∫ ω in S, G ω ∂μ) =
      t*fareyMomentTail μ G t + ∫ u in Ioi t, fareyMomentTail μ G u := by
    rw [integral_sub hGi (integrable_const t),integral_const,smul_eq_mul] at hrest
    change (∫ ω in S, G ω ∂μ) - (μ.restrict S).real univ * t = _ at hrest
    rw [measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter] at hrest
    change (∫ ω in S, G ω ∂μ) - fareyMomentTail μ G t * t = _ at hrest
    linarith
  have hni : 0≤ᵐ[μ.restrict S] fun ω => G ω / ∫ a, G a ∂μ := by
    filter_upwards [ae_restrict_of_ae hn] with ω hω
    exact div_nonneg hω hm.le
  have hden : Integrable (fun ω => G ω / ∫ a, G a ∂μ) (μ.restrict S) :=
    (density_integrable μ G hG).restrict
  change ((fareyPositionMeasure μ G) S).toReal = _
  rw [fareyPositionMeasure,withDensity_apply _ hS,←ofReal_integral_eq_lintegral_ofReal hden hni,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hni),integral_div,hsum]

private theorem tail_meas (μ : Measure Ω) [IsProbabilityMeasure μ] (G : Ω → ℝ) :
    Measurable (fareyMomentTail μ G) := by
  apply Antitone.measurable
  intro a b hab
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (fun ω hω => hab.trans_lt hω))

private theorem tail_nn (μ : Measure Ω) (G : Ω → ℝ) (t : ℝ) :
    0≤fareyMomentTail μ G t := ENNReal.toReal_nonneg

private theorem inv_sq_rpow {u : ℝ} (hu : 0<u) :
    u^(-2:ℝ)=1/u^2 := by
  rw [Real.rpow_neg hu.le,Real.rpow_two,one_div]

private theorem integral_tail_power {t : ℝ} (ht : 0<t) :
    (∫ u in Ioi t, u^(-2:ℝ))=1/t := by
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) ht]
  norm_num [Real.rpow_neg_one,one_div]

/-- The integral of a tail equivalent to 2/t² is equivalent to 2/t.
Proved by actual comparison integrals, not merely formal manipulation
of asymptotic expressions.
Math Workspace anchor: h-a5fc9db697c87463 -/
theorem farey_tail_integral_asymptotic (μ : Measure Ω) [IsProbabilityMeasure μ] (G : Ω → ℝ)
    (htail : Tendsto (fun u : ℝ => u^2*fareyMomentTail μ G u) atTop (𝓝 2)) :
    Tendsto (fun t : ℝ => t*(∫ u in Ioi t, fareyMomentTail μ G u)) atTop (𝓝 2) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have hl := htail.eventually_const_lt (show (2:ℝ)-ε/2<2 by linarith)
  have hu := htail.eventually_lt_const (show (2:ℝ)<2+ε/2 by linarith)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hl.and hu)
  refine ⟨max 1 A,fun t ht => ?_⟩
  have ht0 : 0<t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have hcomp : ∀ u>t, (2-ε/2)*u^(-2:ℝ)≤fareyMomentTail μ G u ∧
      fareyMomentTail μ G u≤(2+ε/2)*u^(-2:ℝ) := by
    intro u hu
    have hu0 : 0<u := ht0.trans hu
    have hh := hA u ((le_max_right _ _).trans (ht.trans hu.le))
    rw [inv_sq_rpow hu0]
    constructor
    · rw [mul_one_div,div_le_iff₀ (sq_pos_of_pos hu0)]
      linarith [hh.1]
    · rw [mul_one_div,le_div_iff₀ (sq_pos_of_pos hu0)]
      linarith [hh.2]
  have hp : IntegrableOn (fun u : ℝ => u^(-2:ℝ)) (Ioi t) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ht0
  have hlow : IntegrableOn (fun u : ℝ => (2-ε/2)*u^(-2:ℝ)) (Ioi t) := hp.const_mul _
  have hhigh : IntegrableOn (fun u : ℝ => (2+ε/2)*u^(-2:ℝ)) (Ioi t) := hp.const_mul _
  have htar : IntegrableOn (fareyMomentTail μ G) (Ioi t) := by
    apply hhigh.mono' (tail_meas μ G).aestronglyMeasurable
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi t))] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (tail_nn μ G u)]
    exact (hcomp u hu).2
  have h₁ := setIntegral_mono_on hlow htar measurableSet_Ioi (fun u hu => (hcomp u hu).1)
  have h₂ := setIntegral_mono_on htar hhigh measurableSet_Ioi (fun u hu => (hcomp u hu).2)
  rw [integral_const_mul,integral_tail_power ht0] at h₁ h₂
  have hh₁ := mul_le_mul_of_nonneg_left h₁ ht0.le
  have hh₂ := mul_le_mul_of_nonneg_left h₂ ht0.le
  have hc₁ : t*((2-ε/2)*(1/t)) = 2-ε/2 := by field_simp
  have hc₂ : t*((2+ε/2)*(1/t)) = 2+ε/2 := by field_simp
  rw [hc₁] at hh₁
  rw [hc₂] at hh₂
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- The actual normalized position tail is equivalent to 12/(π²t), given
the original tail and the stated positive mean. No general distribution
convergence theorem is assumed beyond these precise premises.
Math Workspace anchor: h-a5fc9db697c87463 -/
theorem farey_position_tail_asymptotic (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → ℝ) (hG : Integrable G μ) (hMeas : Measurable G) (hn : 0≤ᵐ[μ] G)
    (hmean : (∫ a, G a ∂μ)=Real.pi^2/3)
    (htail : Tendsto (fun t : ℝ => t^2*fareyMomentTail μ G t) atTop (𝓝 2)) :
    Tendsto (fun t : ℝ => t*fareyMomentTail (fareyPositionMeasure μ G) G t)
      atTop (𝓝 (12/Real.pi^2)) := by
  have hm : 0<∫ a, G a ∂μ := by rw [hmean]; positivity
  have h := (htail.add (farey_tail_integral_asymptotic μ G htail)).div_const (∫ a,G a ∂μ)
  have he : ((2:ℝ)+2)/(∫ a,G a ∂μ) = 12/Real.pi^2 := by rw [hmean]; ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  change _ = t*fareyMomentTail (fareyPositionMeasure μ G) G t
  rw [farey_position_tail_identity μ G hG hMeas hn hm]
  ring

private theorem finite_mean_tail_integrable (ν : Measure Ω) [IsProbabilityMeasure ν]
    (G : Ω → ℝ) (hG : Integrable G ν) (hn : 0≤ᵐ[ν] G) :
    IntegrableOn (fareyMomentTail ν G) (Ioi 0) := by
  have hEq := lintegral_eq_lintegral_meas_lt ν hn hG.aemeasurable
  have hfin : (∫⁻ ω, ENNReal.ofReal (G ω) ∂ν) < ∞ := hG.lintegral_lt_top
  have hconv : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (fareyMomentTail ν G t)) =
      ∫⁻ t in Ioi (0:ℝ), ν {ω | t<G ω} := by
    apply lintegral_congr
    intro t
    rw [fareyMomentTail,ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hne : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (fareyMomentTail ν G t)) ≠ ∞ := by
    rw [hconv,←hEq]; exact hfin.ne
  exact (lintegral_ofReal_ne_top_iff_integrable (tail_meas ν G).aestronglyMeasurable
    (Eventually.of_forall (tail_nn ν G))).mp hne

/-- A positive inverse-linear tail forces an infinite extended expectation.
Math Workspace anchor: h-a5fc9db697c87463 -/
theorem farey_inverse_linear_tail_infinite (ν : Measure Ω) [IsProbabilityMeasure ν]
    (G : Ω → ℝ) (hmeas : Measurable G) (hn : 0≤ᵐ[ν] G) {c : ℝ} (hc : 0<c)
    (htail : Tendsto (fun t : ℝ => t*fareyMomentTail ν G t) atTop (𝓝 c)) :
    (∫⁻ ω, ENNReal.ofReal (G ω) ∂ν)=∞ := by
  by_contra hne
  have hG : Integrable G ν :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hn).mp hne
  have htaili := finite_mean_tail_integrable ν G hG hn
  obtain ⟨A,hA⟩ := eventually_atTop.mp (htail.eventually_const_lt (show c/2<c by linarith))
  let T := max 1 A
  have hT : 0<T := zero_lt_one.trans_le (le_max_left _ _)
  have hfar : IntegrableOn (fareyMomentTail ν G) (Ioi T) :=
    htaili.mono_set (Ioi_subset_Ioi hT.le)
  have hbad : IntegrableOn (fun t : ℝ => (c/2)*t^(-1:ℝ)) (Ioi T) := by
    apply hfar.mono' (measurable_const.mul (measurable_id.pow measurable_const)).aestronglyMeasurable
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi T))] with t ht
    have ht0 : 0<t := hT.trans ht
    have hh := hA t ((le_max_right 1 A).trans ht.le)
    change ‖(c/2)*t^(-1:ℝ)‖ ≤ fareyMomentTail ν G t
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_neg_one,←div_eq_mul_inv,
      div_le_iff₀ ht0]
    linarith
  have hbad' : IntegrableOn (fun t : ℝ => t^(-1:ℝ)) (Ioi T) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity : c/2≠0)) _).mp hbad
  have hh := (integrableOn_Ioi_rpow_iff hT).mp hbad'
  linarith

/-- Specializing to the actual normalized position law, with the original
Farey limiting mean and tail, yields an infinite position-weighted mean.
Math Workspace anchor: h-a5fc9db697c87463 -/
theorem farey_position_mean_infinite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → ℝ) (hG : Integrable G μ) (hMeas : Measurable G) (hn : 0≤ᵐ[μ] G)
    (hmean : (∫ a, G a ∂μ)=Real.pi^2/3)
    (htail : Tendsto (fun t : ℝ => t^2*fareyMomentTail μ G t) atTop (𝓝 2)) :
    (∫⁻ ω, ENNReal.ofReal (G ω) ∂fareyPositionMeasure μ G)=∞ := by
  have hm : 0<∫ a,G a ∂μ := by rw [hmean]; positivity
  letI : IsProbabilityMeasure (fareyPositionMeasure μ G) := farey_position_probability μ G hG hn hm
  have hνnn : 0≤ᵐ[fareyPositionMeasure μ G] G := by
    apply (withDensity_absolutelyContinuous μ _).ae_le
    exact hn
  exact farey_inverse_linear_tail_infinite (fareyPositionMeasure μ G) G hMeas hνnn
    (by positivity) (farey_position_tail_asymptotic μ G hG hMeas hn hmean htail)

end MathLibrary.ClassicalNumberTheory
