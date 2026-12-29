import MathLibrary.OpticalCoherence.CountableBernoulliLegendreExpansion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory ProbabilityTheory Filter Set unitInterval
open scoped ENNReal NNReal Topology ProbabilityTheory unitInterval
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-9fa34ded4bc1707a。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem comparable_power_ratio_bounds (D z:ℝ→ℝ) (a b α β:ℝ)
    (hD:Tendsto D atTop atTop)
    (hc:∀ᶠ c in atTop,a*(D c)^α≤z c ∧ z c≤b*(D c)^α) :
    ∀ᶠ c in atTop,a*(D c)^(α-β)≤z c/(D c)^β ∧
      z c/(D c)^β≤b*(D c)^(α-β) := by
  filter_upwards [hD.eventually_ge_atTop 1,hc] with c hDc hz
  have hd:0<D c:=by linarith
  have hpow:0<(D c)^β:=Real.rpow_pos_of_pos hd _
  rw [Real.rpow_sub hd]
  constructor
  · rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right hz.1 hpow.le
  · rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right hz.2 hpow.le

/-- Math Workspace anchor: h-9fa34ded4bc1707a。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem power_scale_change_atTop (D z:ℝ→ℝ) (α β b:ℝ) (hαβ:β<α) (hb:0<b)
    (hD:Tendsto D atTop atTop) (hz:Tendsto (fun c=>z c/(D c)^α) atTop (𝓝 b)) :
    Tendsto (fun c=>z c/(D c)^β) atTop atTop := by
  have hpow:Tendsto (fun c=>(D c)^(α-β)) atTop atTop:=
    (tendsto_rpow_atTop (sub_pos.mpr hαβ)).comp hD
  have hh:=Filter.Tendsto.atTop_mul_pos hb hpow hz
  apply hh.congr'
  filter_upwards [hD.eventually_ge_atTop 1] with c hc
  have hd:0<D c:=by linarith
  rw [Real.rpow_sub hd]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hd α),ne_of_gt (Real.rpow_pos_of_pos hd β)]

/-- Math Workspace anchor: h-9fa34ded4bc1707a。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem power_scale_change_zero (D z:ℝ→ℝ) (α β b:ℝ) (hαβ:α<β)
    (hD:Tendsto D atTop atTop) (hz:Tendsto (fun c=>z c/(D c)^α) atTop (𝓝 b)) :
    Tendsto (fun c=>z c/(D c)^β) atTop (𝓝 0) := by
  have hpow:Tendsto (fun c=>(D c)^(α-β)) atTop (𝓝 0):=by
    have hh:=(tendsto_rpow_neg_atTop (sub_pos.mpr hαβ)).comp hD
    simpa only [neg_sub] using hh
  have hh:=hpow.mul hz
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [hD.eventually_ge_atTop 1] with c hc
  have hd:0<D c:=by linarith
  rw [Real.rpow_sub hd]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hd α),ne_of_gt (Real.rpow_pos_of_pos hd β)]

/-- Math Workspace anchor: h-9fa34ded4bc1707a。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem power_scale_cube_critical (D z:ℝ→ℝ) (b:ℝ)
    (hD:Tendsto D atTop atTop) (hz:Tendsto (fun c=>z c/(D c)^(2/3:ℝ)) atTop (𝓝 b)) :
    Tendsto (fun c=>z c^3/(D c)^2) atTop (𝓝 (b^3)) := by
  apply (hz.pow 3).congr'
  filter_upwards [hD.eventually_ge_atTop 1] with c hc
  have hd:0<D c:=by linarith
  have he:((D c)^(2/3:ℝ))^3=(D c)^2:=by
    calc
      _=((D c)^(2/3:ℝ))^(3:ℝ):=(Real.rpow_natCast _ 3).symm
      _=(D c)^((2/3:ℝ)*3):=(Real.rpow_mul hd.le _ _).symm
      _=_:=by rw [show (2/3:ℝ)*3=(2:ℝ) by norm_num];exact Real.rpow_natCast _ 2
  rw [div_pow,he]

/-- Math Workspace anchor: h-6b0850868c040909。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem power_scale_fourth_symmetric (D z:ℝ→ℝ)
    (hD:Tendsto D atTop atTop) (hz:Tendsto (fun c=>z c/(D c)^(3/4:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun c=>z c^4/(D c)^3) atTop (𝓝 0) := by
  have hh:=hz.pow 4
  rw [zero_pow (by decide : (4:ℕ)≠0)] at hh
  apply hh.congr'
  filter_upwards [hD.eventually_ge_atTop 1] with c hc
  have hd:0<D c:=by linarith
  have he:((D c)^(3/4:ℝ))^4=(D c)^3:=by
    calc
      _=((D c)^(3/4:ℝ))^(4:ℝ):=(Real.rpow_natCast _ 4).symm
      _=(D c)^((3/4:ℝ)*4):=(Real.rpow_mul hd.le _ _).symm
      _=_:=by rw [show (3/4:ℝ)*4=(3:ℝ) by norm_num];exact Real.rpow_natCast _ 3
  rw [div_pow,he]

/-- Math Workspace anchor: h-9fa34ded4bc1707a。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem moderate_three_fifths_scale (D z:ℝ→ℝ) (a b:ℝ) (ha:0<a)
    (hD:Tendsto D atTop atTop)
    (hc:∀ᶠ c in atTop,a*(D c)^(3/5:ℝ)≤z c ∧ z c≤b*(D c)^(3/5:ℝ)) :
    Tendsto (fun c=>z c/Real.sqrt (D c)) atTop atTop ∧
    Tendsto (fun c=>z c/D c) atTop (𝓝 0) ∧
    Tendsto (fun c=>z c/(D c)^(2/3:ℝ)) atTop (𝓝 0) := by
  have hpos:∀ᶠ c in atTop,0≤z c:=by
    filter_upwards [hD.eventually_ge_atTop 1,hc] with c hDc hz
    exact (mul_nonneg ha.le (Real.rpow_nonneg (by linarith) _)).trans hz.1
  have hlarge:∀ᶠ c in atTop,a*(D c)^(1/10:ℝ)≤z c/Real.sqrt (D c):=by
    have hh:=comparable_power_ratio_bounds D z a b (3/5) (1/2) hD hc
    filter_upwards [hh] with c hcc
    rw [Real.sqrt_eq_rpow]
    exact (show a*(D c)^(3/5-1/2:ℝ)≤_ from hcc.1).trans_eq rfl |> fun h=>by
      rw [show (3/5-1/2:ℝ)=(1/10:ℝ) by norm_num] at h
      exact h
  have hlt:Tendsto (fun c=>a*(D c)^(1/10:ℝ)) atTop atTop:=
    (tendsto_const_mul_atTop_of_pos ha).mpr ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp hD)
  refine ⟨tendsto_atTop_mono' atTop hlarge hlt,?_,?_⟩
  · have hu:Tendsto (fun c=>b*(D c)^(-(2/5):ℝ)) atTop (𝓝 0):=by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/5)).comp hD).const_mul b
    apply squeeze_zero' _ _ hu
    · filter_upwards [hpos,hD.eventually_ge_atTop 1] with c hz hDc
      exact div_nonneg hz (by linarith)
    · have hh:=comparable_power_ratio_bounds D z a b (3/5) 1 hD hc
      filter_upwards [hh] with c hcc
      rw [Real.rpow_one,show (3/5-1:ℝ)= -(2/5) by norm_num] at hcc
      exact hcc.2
  · have hu:Tendsto (fun c=>b*(D c)^(-(1/15):ℝ)) atTop (𝓝 0):=by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/15)).comp hD).const_mul b
    apply squeeze_zero' _ _ hu
    · filter_upwards [hpos,hD.eventually_ge_atTop 1] with c hz hDc
      exact div_nonneg hz (Real.rpow_nonneg (by linarith) _)
    · have hh:=comparable_power_ratio_bounds D z a b (3/5) (2/3) hD hc
      filter_upwards [hh] with c hcc
      rw [show (3/5-2/3:ℝ)= -(1/15) by norm_num] at hcc
      exact hcc.2


section Family
variable {Ω:Type*} [MeasurableSpace Ω] (μ:ℝ→Measure Ω) [∀ c,IsProbabilityMeasure (μ c)]
variable (X:ℝ→ℕ→Ω→ℝ) (p:ℝ→ℕ→ℝ)
variable (h:∀ c,IndependentBernoulliSpectrum (μ c) (X c) (p c)) (hp:∀ c,Summable (p c))
include h hp

/-- Math Workspace anchor: h-9fa34ded4bc1707a。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem bernoulli_source_ex364_three_fifths (m:ℝ→ℤ) (a b:ℝ) (ha:0<a)
    (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
    (hc:∀ᶠ c in atTop,a*(∑' j,bernoulliSpectralVariance (p c) j)^(3/5:ℝ)≤
      signedModerateOffset (p c) (m c) 1 ∧ signedModerateOffset (p c) (m c) 1≤
      b*(∑' j,bernoulliSpectralVariance (p c) j)^(3/5:ℝ)) :
    let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
    let z:=fun c=>signedModerateOffset (p c) (m c) 1
    Tendsto (fun c=>z c/Real.sqrt (D c)) atTop atTop ∧
    Tendsto (fun c=>z c/D c) atTop (𝓝 0) ∧
    Tendsto (fun c=>z c/(D c)^(2/3:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun c=>(μ c).real {ω|m c≤(bernoulliSpectralTotalNat (X c) ω:ℤ)} /
      (Real.sqrt (D c)/(z c*Real.sqrt (2*Real.pi))*Real.exp (-(z c^2/(2*D c))))) atTop (𝓝 1) := by
  dsimp only
  obtain ⟨hl,hs,hw⟩:=moderate_three_fifths_scale (fun c=>∑' j,bernoulliSpectralVariance (p c) j)
    (fun c=>signedModerateOffset (p c) (m c) 1) a b ha hD hc
  refine ⟨hl,hs,hw,?_⟩
  simpa only [bernoulli_side_tail_upper] using
    bernoulli_source_gaussian_moderate_tail μ X p h hp 1 (Or.inl rfl) m hD hl hw

/-- Math Workspace anchor: h-9fa34ded4bc1707a。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem bernoulli_source_ex364_critical (m:ℝ→ℤ) (b γ:ℝ) (hb:0<b) (hγ:γ≠0)
    (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
    (hz:Tendsto (fun c=>signedModerateOffset (p c) (m c) 1/
      (∑' j,bernoulliSpectralVariance (p c) j)^(2/3:ℝ)) atTop (𝓝 b))
    (hk:Tendsto (fun c=>bernoulliThirdCumulant (p c)/(∑' j,bernoulliSpectralVariance (p c) j)) atTop (𝓝 γ)) :
    let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
    let z:=fun c=>signedModerateOffset (p c) (m c) 1
    let s:=fun c=>moderateMatchingRadius (p c) (m c) 1
    Tendsto (fun c=>bernoulliThirdCumulant (p c)*z c^3/(6*(D c)^3)) atTop (𝓝 (γ*b^3/6)) ∧
    Tendsto (fun c=>z c^4/(D c)^3) atTop (𝓝 0) ∧
    Tendsto (fun c=>z c^2/(2*D c)-bernoulliSaddleRate (μ c) (X c) (p c) (s c) (m c)) atTop (𝓝 (γ*b^3/6)) ∧
    Tendsto (fun c=>(μ c).real {ω|m c≤(bernoulliSpectralTotalNat (X c) ω:ℤ)} /
      (Real.sqrt (D c)/(z c*Real.sqrt (2*Real.pi))*Real.exp (-(z c^2/(2*D c))))) atTop
      (𝓝 (Real.exp (γ*b^3/6))) ∧ Real.exp (γ*b^3/6)≠1 := by
  dsimp only
  let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
  let z:=fun c=>signedModerateOffset (p c) (m c) 1
  let s:=fun c=>moderateMatchingRadius (p c) (m c) 1
  let k:=fun c=>bernoulliThirdCumulant (p c)
  let Rate:=fun c=>bernoulliSaddleRate (μ c) (X c) (p c) (s c) (m c)
  let Q:=fun c=>z c^2/(2*D c)
  let P:=fun c=>bernoulliSideTail (μ c) (X c) (m c) 1
  let H:=fun c=>Real.sqrt (D c)/(z c*Real.sqrt (2*Real.pi))
  let C:=fun c=>k c*z c^3/(6*D c^3)
  have hl:Tendsto (fun c=>z c/Real.sqrt (D c)) atTop atTop:=by
    simpa only [Real.sqrt_eq_rpow] using
      power_scale_change_atTop D z (2/3) (1/2) b (by norm_num) hb hD hz
  have hs:Tendsto (fun c=>z c/D c) atTop (𝓝 0):=by
    simpa only [Real.rpow_one] using power_scale_change_zero D z (2/3) 1 b (by norm_num) hD hz
  have hCube:=power_scale_cube_critical D z b hD hz
  have hFourth:Tendsto (fun c=>z c^4/D c^3) atTop (𝓝 0):=by
    have hh:=hCube.mul hs
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hD.eventually_ge_atTop 1] with c hDc
    have hd:0<D c:=by linarith
    field_simp [ne_of_gt hd]
  have hC:Tendsto C atTop (𝓝 (γ*b^3/6)):=by
    have hh:=(hk.mul hCube).div_const 6
    apply hh.congr'
    filter_upwards [hD.eventually_ge_atTop 1] with c hDc
    have hd:0<D c:=by linarith
    change (k c/D c*(z c^3/D c^2))/6=k c*z c^3/(6*D c^3)
    field_simp [ne_of_gt hd]
  have hR:Tendsto (fun c=>Rate c-(Q c-C c)) atTop (𝓝 0):=by
    have hBound:Tendsto (fun c=>legendreAbsoluteConstant*(z c^4/D c^3)) atTop (𝓝 0):=by
      simpa using hFourth.const_mul legendreAbsoluteConstant
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ hBound
    filter_upwards [bernoulli_moderate_radius_eventual_match μ X p h hp 1 (Or.inl rfl) m hD hs hl] with c hc
    have hs0:0<s c:=(moderate_matching_radius_pos_le_one _ _ _).1
    have hs1:s c≤1:=(moderate_matching_radius_pos_le_one _ _ _).2
    have heq:signedModerateOffset (p c) (m c) 1=(m c:ℝ)-(∑' j,p c j):=by simp [signedModerateOffset]
    have hError:|Rate c-(Q c-C c)|≤legendreAbsoluteConstant*|z c|^4/D c^3:=by
      have hh:=(bernoulli_matched_legendre_cubic (h c) (hp c) 1 (Or.inl rfl) (m c) (s c) hs0 hs1 hc.1 hc.2.1 hc.2.2).2
      simpa only [Int.cast_one,one_mul,←heq] using hh
    rw [abs_of_pos hc.2.1] at hError
    exact hError.trans_eq (by unfold z;ring_nf)
  have hExpArg:Tendsto (fun c=>Q c-Rate c) atTop (𝓝 (γ*b^3/6)):=by
    have hh:=hC.sub hR
    rw [sub_zero] at hh
    exact hh.congr (fun c=>by ring_nf)
  have hExp:Tendsto (fun c=>Real.exp (Q c-Rate c)) atTop (𝓝 (Real.exp (γ*b^3/6))):=
    Real.continuous_exp.continuousAt.tendsto.comp hExpArg
  have hmoderate:=bernoulli_source_moderate_multiplicative_tail μ X p h hp 1 (Or.inl rfl) m hD hs hl
  have hlim:=hmoderate.mul hExp
  rw [one_mul] at hlim
  refine ⟨hC,hFourth,hExpArg,?_,?_⟩
  · apply hlim.congr'
    filter_upwards [bernoulli_moderate_radius_eventual_match μ X p h hp 1 (Or.inl rfl) m hD hs hl] with c hc
    simp only [Int.cast_one,one_mul,←bernoulli_side_tail_upper]
    change P c/(H c*Real.exp (-Rate c))*Real.exp (Q c-Rate c)=P c/(H c*Real.exp (-Q c))
    rw [show Q c-Rate c= -Rate c-(-Q c) by ring_nf,Real.exp_sub]
    have hDp:0<D c:=hc.1
    have hz':0<z c:=hc.2.1
    have hH:0<H c:=by unfold H;positivity
    field_simp [ne_of_gt hH,ne_of_gt (Real.exp_pos (-Rate c)),ne_of_gt (Real.exp_pos (-Q c))]
  · intro heq
    have he':γ*b^3/6=0:=Real.exp_injective (by simpa using heq)
    exact (div_ne_zero (mul_ne_zero hγ (pow_ne_zero _ (ne_of_gt hb))) (by norm_num)) he'


/-- Math Workspace anchor: h-6b0850868c040909。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem bernoulli_zero_skew_moderate_three_quarters (e:ℤ) (he:e=1∨e= -1) (m:ℝ→ℤ)
    (hk:∀ c,bernoulliThirdCumulant (p c)=0)
    (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
    (hzlarge:Tendsto (fun c=>signedModerateOffset (p c) (m c) e/
      Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)) atTop atTop)
    (hzsmall:Tendsto (fun c=>signedModerateOffset (p c) (m c) e/
      (∑' j,bernoulliSpectralVariance (p c) j)^(3/4:ℝ)) atTop (𝓝 0)) :
    let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
    let z:=fun c=>signedModerateOffset (p c) (m c) e
    Tendsto (fun c=>bernoulliSideTail (μ c) (X c) (m c) e/
      (Real.sqrt (D c)/(z c*Real.sqrt (2*Real.pi))*Real.exp (-(z c^2/(2*D c))))) atTop (𝓝 1) := by
  dsimp only
  let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
  let z:=fun c=>signedModerateOffset (p c) (m c) e
  let x:=fun c=>(m c:ℝ)-(∑' j,p c j)
  let r:=fun c=>moderateMatchingRadius (p c) (m c) e
  let s:=fun c=>(e:ℝ)*r c
  let Rate:=fun c=>bernoulliSaddleRate (μ c) (X c) (p c) (s c) (m c)
  let Q:=fun c=>z c^2/(2*D c)
  let P:=fun c=>bernoulliSideTail (μ c) (X c) (m c) e
  let H:=fun c=>Real.sqrt (D c)/(z c*Real.sqrt (2*Real.pi))
  have hs:Tendsto (fun c=>z c/D c) atTop (𝓝 0):=by
    simpa only [Real.rpow_one] using power_scale_change_zero D z (3/4) 1 0 (by norm_num) hD hzsmall
  have hFourth:=power_scale_fourth_symmetric D z hD hzsmall
  have hErr:Tendsto (fun c=>Rate c-Q c) atTop (𝓝 0):=by
    have hBound:Tendsto (fun c=>legendreAbsoluteConstant*(z c^4/D c^3)) atTop (𝓝 0):=by
      simpa using hFourth.const_mul legendreAbsoluteConstant
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ hBound
    filter_upwards [bernoulli_moderate_radius_eventual_match μ X p h hp e he m hD hs hzlarge] with c hc
    have hr:0<r c:=(moderate_matching_radius_pos_le_one _ _ _).1
    have hr1:r c≤1:=(moderate_matching_radius_pos_le_one _ _ _).2
    have hab:|x c|=z c:=by
      rw [←abs_of_pos (show 0<z c from hc.2.1)]
      unfold z signedModerateOffset x
      rw [abs_mul,(real_side_abs_square e he).1,one_mul]
    have hsq:x c^2=z c^2:=by rw [←hab,sq_abs]
    have hError:= (bernoulli_matched_legendre_cubic (h c) (hp c) e he (m c) (r c) hr hr1 hc.1 hc.2.1 hc.2.2).2
    have hb:|Rate c-(x c^2/(2*D c)-bernoulliThirdCumulant (p c)*x c^3/(6*D c^3))|≤
        legendreAbsoluteConstant*|x c|^4/D c^3:=hError
    rw [hk c,zero_mul,zero_div,sub_zero,hab,hsq] at hb
    exact hb.trans_eq (by ring_nf)
  have hExp:Tendsto (fun c=>Real.exp (-(Rate c-Q c))) atTop (𝓝 1):=by
    simpa only [Real.exp_zero,neg_zero] using Real.continuous_exp.continuousAt.tendsto.comp hErr.neg
  have hh:=bernoulli_source_moderate_multiplicative_tail μ X p h hp e he m hD hs hzlarge
  have hlim:=hh.mul hExp
  rw [mul_one] at hlim
  apply hlim.congr'
  filter_upwards [bernoulli_moderate_radius_eventual_match μ X p h hp e he m hD hs hzlarge] with c hc
  change P c/(H c*Real.exp (-Rate c))*Real.exp (-(Rate c-Q c))=P c/(H c*Real.exp (-Q c))
  rw [show -(Rate c-Q c)= -Rate c-(-Q c) by ring_nf,Real.exp_sub]
  have hDp:0<D c:=hc.1
  have hz':0<z c:=hc.2.1
  have hH:0<H c:=by unfold H;positivity
  field_simp [ne_of_gt hH,ne_of_gt (Real.exp_pos (-Rate c)),ne_of_gt (Real.exp_pos (-Q c))]

end Family

/-- Math Workspace anchor: h-6b0850868c040909。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
def halfFiniteBernoulliReal (n j:ℕ) : ℝ := if j<n then 1/2 else 0

/-- Math Workspace anchor: h-6b0850868c040909。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
def halfFiniteBernoulliProb (n j:ℕ) : I :=
  ⟨halfFiniteBernoulliReal n j,by unfold halfFiniteBernoulliReal;split <;> norm_num⟩

/-- Math Workspace anchor: h-6b0850868c040909。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem half_finite_bernoulli_summable (n:ℕ) : Summable (halfFiniteBernoulliReal n) := by
  apply summable_of_ne_finset_zero (s:=Finset.range n)
  intro j hj
  simp [halfFiniteBernoulliReal,Finset.mem_range.not.mp hj]

/-- Math Workspace anchor: h-6b0850868c040909。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem half_finite_bernoulli_family (n:ℕ) :
    IndependentBernoulliSpectrum (spectralBernoulliProduct (halfFiniteBernoulliProb n))
      spectralBernoulliCoordinate (halfFiniteBernoulliReal n) :=
  spectral_bernoulli_actual_family _

/-- Math Workspace anchor: h-6b0850868c040909。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem half_finite_bernoulli_mean_sum (n:ℕ) :
    (∑' j,halfFiniteBernoulliReal n j)=(n:ℝ)/2 := by
  rw [tsum_eq_sum (s:=Finset.range n) (fun j hj=>by simp [halfFiniteBernoulliReal,Finset.mem_range.not.mp hj])]
  calc
    _=∑ j∈Finset.range n,(1/2:ℝ):=Finset.sum_congr rfl (fun j hj=>if_pos (Finset.mem_range.mp hj))
    _=_:=by simp [Finset.sum_const];ring_nf

/-- Math Workspace anchor: h-6b0850868c040909。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem half_finite_bernoulli_variance_sum (n:ℕ) :
    (∑' j,bernoulliSpectralVariance (halfFiniteBernoulliReal n) j)=(n:ℝ)/4 := by
  rw [tsum_eq_sum (s:=Finset.range n) (fun j hj=>by
    simp [bernoulliSpectralVariance,halfFiniteBernoulliReal,Finset.mem_range.not.mp hj])]
  calc
    _=∑ j∈Finset.range n,(1/4:ℝ):=by
      apply Finset.sum_congr rfl
      intro j hj
      simp [bernoulliSpectralVariance,halfFiniteBernoulliReal,Finset.mem_range.mp hj]
      norm_num
    _=_:=by simp [Finset.sum_const];ring_nf

/-- Math Workspace anchor: h-6b0850868c040909。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem half_finite_bernoulli_third_sum (n:ℕ) :
    bernoulliThirdCumulant (halfFiniteBernoulliReal n)=0 := by
  unfold bernoulliThirdCumulant
  have he:(fun j=>bernoulliSpectralVariance (halfFiniteBernoulliReal n) j*
      (1-2*halfFiniteBernoulliReal n j))=(fun _ :ℕ=> (0:ℝ)):=by
    funext j
    unfold bernoulliSpectralVariance halfFiniteBernoulliReal
    split <;> norm_num
  rw [he,tsum_zero]

/-- Math Workspace anchor: h-6b0850868c040909。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem half_finite_signed_offset (n:ℕ) (m:ℤ) :
    signedModerateOffset (halfFiniteBernoulliReal n) m (-1)=(n:ℝ)/2-(m:ℝ) := by
  rw [signedModerateOffset,half_finite_bernoulli_mean_sum]
  push_cast
  ring_nf

/-- Math Workspace anchor: h-6b0850868c040909。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem half_finite_bernoulli_actual_moments (n:ℕ) :
    (∫ ω,bernoulliSpectralTotal spectralBernoulliCoordinate ω ∂
      spectralBernoulliProduct (halfFiniteBernoulliProb n))=(n:ℝ)/2 ∧
    Var[bernoulliSpectralTotal spectralBernoulliCoordinate;spectralBernoulliProduct (halfFiniteBernoulliProb n)]=(n:ℝ)/4 ∧
    (∫ ω,(bernoulliCenteredCount spectralBernoulliCoordinate (halfFiniteBernoulliReal n) ω)^3 ∂
      spectralBernoulliProduct (halfFiniteBernoulliProb n))=0 := by
  exact ⟨(bernoulli_spectral_total_mean (half_finite_bernoulli_family n) (half_finite_bernoulli_summable n)).trans
      (half_finite_bernoulli_mean_sum n),
    (bernoulli_spectral_total_variance (half_finite_bernoulli_family n) (half_finite_bernoulli_summable n)).trans
      (half_finite_bernoulli_variance_sum n),
    (bernoulli_actual_centered_third_moment (half_finite_bernoulli_family n) (half_finite_bernoulli_summable n)).trans
      (half_finite_bernoulli_third_sum n)⟩

/-- Math Workspace anchor: h-6b0850868c040909。实际Bernoulli临界偏度与对称计数宽尺度尾。 -/
theorem bernoulli_source_ex365 (n:ℝ→ℕ) (m:ℝ→ℤ)
    (hD:Tendsto (fun c=>(n c:ℝ)/4) atTop atTop)
    (hzlarge:Tendsto (fun c=>((n c:ℝ)/2-(m c:ℝ))/Real.sqrt ((n c:ℝ)/4)) atTop atTop)
    (hzsmall:Tendsto (fun c=>((n c:ℝ)/2-(m c:ℝ))/((n c:ℝ)/4)^(3/4:ℝ)) atTop (𝓝 0)) :
    let D:=fun c=>(n c:ℝ)/4
    let z:=fun c=>(n c:ℝ)/2-(m c:ℝ)
    Tendsto (fun c=>(spectralBernoulliProduct (halfFiniteBernoulliProb (n c))).real
      {ω|(bernoulliSpectralTotalNat spectralBernoulliCoordinate ω:ℤ)≤m c}/
      (Real.sqrt (D c)/(z c*Real.sqrt (2*Real.pi))*Real.exp (-(z c^2/(2*D c))))) atTop (𝓝 1) ∧
      (2/3:ℝ)<3/4 := by
  dsimp only
  let μ:=fun c=>spectralBernoulliProduct (halfFiniteBernoulliProb (n c))
  let X:=fun _ : ℝ=>spectralBernoulliCoordinate
  let p:=fun c=>halfFiniteBernoulliReal (n c)
  haveI hμ:∀ c,IsProbabilityMeasure (μ c):=fun c=>by unfold μ;infer_instance
  have h:∀ c,IndependentBernoulliSpectrum (μ c) (X c) (p c):=fun c=>half_finite_bernoulli_family (n c)
  have hp:∀ c,Summable (p c):=fun c=>half_finite_bernoulli_summable (n c)
  have h0:∀ c,bernoulliThirdCumulant (p c)=0:=fun c=>half_finite_bernoulli_third_sum (n c)
  have hDt:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop:=by
    unfold p
    simp_rw [half_finite_bernoulli_variance_sum]
    exact hD
  have hzl:Tendsto (fun c=>signedModerateOffset (p c) (m c) (-1)/
    Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)) atTop atTop:=by
    unfold p
    simp_rw [half_finite_signed_offset,half_finite_bernoulli_variance_sum]
    exact hzlarge
  have hzs:Tendsto (fun c=>signedModerateOffset (p c) (m c) (-1)/
    (∑' j,bernoulliSpectralVariance (p c) j)^(3/4:ℝ)) atTop (𝓝 0):=by
    unfold p
    simp_rw [half_finite_signed_offset,half_finite_bernoulli_variance_sum]
    exact hzsmall
  have hh:=bernoulli_zero_skew_moderate_three_quarters μ X p h hp (-1) (Or.inr rfl) m h0 hDt hzl hzs
  unfold μ X p at hh
  simp_rw [half_finite_signed_offset,half_finite_bernoulli_variance_sum,bernoulli_side_tail_lower] at hh
  exact ⟨hh,by norm_num⟩

end MathLibrary.OpticalCoherence
