import MathLibrary.OpticalCoherence.CountableBernoulliMatchedModerateTail

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-69a19926e70ac5a6。真实 Bernoulli Legendre 三阶展开与 Gaussian 相对尾近似。 -/
theorem real_vanishing_derivative_power_bound (F F1:ℝ→ℝ) (r B:ℝ) (n:ℕ)
    (hB:0≤B) (hF:∀ w,‖w‖≤r→HasDerivAt F (F1 w) w) (hz:F 0=0)
    (hb:∀ w,‖w‖≤r→‖F1 w‖≤B*‖w‖^n) (z:ℝ) (hZ:‖z‖≤r) :
    ‖F z‖≤B*‖z‖^(n+1) := by
  let S:=Metric.closedBall (0:ℝ) ‖z‖
  have hnorm:∀ w∈S,‖w‖≤‖z‖:=by intro w hw; simpa only [S,Metric.mem_closedBall,dist_zero_right] using hw
  have hder:∀ w∈S,DifferentiableAt ℝ F w:=fun w hw=>(hF w ((hnorm w hw).trans hZ)).differentiableAt
  have hbd:∀ w∈S,‖deriv F w‖≤B*‖z‖^n:=by
    intro w hw
    have hwr:‖w‖≤r:=(hnorm w hw).trans hZ
    rw [(hF w hwr).deriv]
    exact (hb w hwr).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm w hw) n) hB)
  have h0:(0:ℝ)∈S:=Metric.mem_closedBall_self (norm_nonneg z)
  have h1:z∈S:=by simp [S,Metric.mem_closedBall,dist_zero_right]
  have hc:=Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ) hder hbd (convex_closedBall (0:ℝ) ‖z‖) h0 h1
  rw [hz,sub_zero,sub_zero] at hc
  rw [pow_succ,←mul_assoc]
  exact hc

section Actual
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-69a19926e70ac5a6。真实 Bernoulli Legendre 三阶展开与 Gaussian 相对尾近似。 -/
theorem bernoulli_real_fourth_uniform_bound (hp:Summable p) (s:ℝ) (hs:|s|≤1) :
    ‖bernoulliTiltSeries4 p s‖≤Real.exp 1*(∑' j,bernoulliSpectralVariance p j) := by
  let v:=bernoulliSpectralVariance p
  have hv:Summable v:=bernoulli_spectral_variance_summable h hp
  have hb(j:ℕ):‖bernoulliTiltFourth (p j) s‖≤Real.exp 1*v j:=by
    rw [Real.norm_eq_abs]
    refine (bernoulli_tilt_fourth_abs_le_variance _ _ (h.p_nonneg j) (h.p_le_one j)).trans ?_
    exact ((bernoulli_tilt_variance_scaled_bounds _ _ (h.p_nonneg j) (h.p_le_one j)).2).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) (bernoulli_spectral_variance_nonneg h j))
  have hsum:Summable (fun j=>‖bernoulliTiltFourth (p j) s‖):=
    Summable.of_nonneg_of_le (fun j=>norm_nonneg _) hb (hv.mul_left _)
  unfold bernoulliTiltSeries4
  calc
    _≤∑' j,‖bernoulliTiltFourth (p j) s‖:=norm_tsum_le_tsum_norm hsum
    _≤∑' j,Real.exp 1*v j:=hsum.tsum_le_tsum hb (hv.mul_left _)
    _=_:=by rw [hv.tsum_mul_left]

/-- Math Workspace anchor: h-69a19926e70ac5a6。真实 Bernoulli Legendre 三阶展开与 Gaussian 相对尾近似。 -/
theorem bernoulli_real_cumulant_taylor (hp:Summable p) (s:ℝ) (hs:|s|≤1) :
    |bernoulliActualCenteredCumulant μ X p s-
      (∑' j,bernoulliSpectralVariance p j)*s^2/2-bernoulliThirdCumulant p*s^3/6|≤
      Real.exp 1*(∑' j,bernoulliSpectralVariance p j)*|s|^4 ∧
    |deriv (bernoulliActualCenteredCumulant μ X p) s-
      (∑' j,bernoulliSpectralVariance p j)*s-bernoulliThirdCumulant p*s^2/2|≤
      Real.exp 1*(∑' j,bernoulliSpectralVariance p j)*|s|^3 := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let k:=bernoulliThirdCumulant p
  let B:=Real.exp 1*D
  let G:=bernoulliActualCenteredCumulant μ X p
  let G1:=fun t=>bernoulliTiltSeries1 p t-(∑' j,p j)
  let G2:=bernoulliTiltSeries2 p
  let G3:=bernoulliTiltSeries3 p
  let G4:=bernoulliTiltSeries4 p
  let R0:=fun t=>G t-D*t^2/2-k*t^3/6
  let R1:=fun t=>G1 t-D*t-k*t^2/2
  let R2:=fun t=>G2 t-D-k*t
  let R3:=fun t=>G3 t-k
  have hB:0≤B:=mul_nonneg (Real.exp_nonneg _) (tsum_nonneg (bernoulli_spectral_variance_nonneg h))
  have h0:G 0=0:=bernoulli_centered_cumulant_zero h hp
  have h1:G1 0=0:=bernoulli_centered_cumulant_first_zero
  have h2:G2 0=D:=by
    unfold G2 D bernoulliTiltSeries2 bernoulliSpectralVariance
    simp_rw [(bernoulli_tilt_at_zero _).2.2.1]
  have h3:G3 0=k:=by
    unfold G3 k bernoulliTiltSeries3 bernoulliThirdCumulant bernoulliSpectralVariance
    simp_rw [(bernoulli_tilt_at_zero _).2.2.2.1]
  have hr0:R0 0=0:=by simp [R0,h0]
  have hr1:R1 0=0:=by simp [R1,h1]
  have hr2:R2 0=0:=by simp [R2,h2]
  have hr3:R3 0=0:=by simp [R3,h3]
  have hd3(t:ℝ)(_ht:‖t‖≤1):HasDerivAt R3 (G4 t) t:=
    (bernoulli_cumulant_series_hasDerivAt4 p hp h.p_nonneg h.p_le_one t).sub_const _
  have hd2(t:ℝ)(_ht:‖t‖≤1):HasDerivAt R2 (R3 t) t:=by
    unfold R2 R3 G2 G3
    convert ((bernoulli_cumulant_series_hasDerivAt3 p hp h.p_nonneg h.p_le_one t).sub_const D).sub
      ((hasDerivAt_id t).const_mul k) using 1
    ring_nf
  have hd1(t:ℝ)(_ht:‖t‖≤1):HasDerivAt R1 (R2 t) t:=by
    unfold R1 R2 G2
    convert ((bernoulli_centered_cumulant_first_hasDerivAt h hp t).sub ((hasDerivAt_id t).const_mul D)).sub
      (((hasDerivAt_id t).pow 2).const_mul k |>.div_const 2) using 1
    simp only [id_eq]
    ring_nf
  have hd0(t:ℝ)(_ht:‖t‖≤1):HasDerivAt R0 (R1 t) t:=by
    unfold R0 R1 G1
    convert ((bernoulli_centered_cumulant_hasDerivAt h hp t).sub
      (((hasDerivAt_id t).pow 2).const_mul D |>.div_const 2)).sub
      (((hasDerivAt_id t).pow 3).const_mul k |>.div_const 6) using 1
    simp only [id_eq]
    ring_nf
  have hB3:∀ w,‖w‖≤1→‖R3 w‖≤B*‖w‖^1:=by
    intro w hw
    exact real_vanishing_derivative_power_bound R3 G4 1 B 0 hB hd3 hr3
      (fun y hy=>by simpa only [pow_zero,mul_one] using
        bernoulli_real_fourth_uniform_bound h hp y (by simpa only [Real.norm_eq_abs] using hy)) w hw
  have hB2:∀ w,‖w‖≤1→‖R2 w‖≤B*‖w‖^2:=
    real_vanishing_derivative_power_bound R2 R3 1 B 1 hB hd2 hr2 hB3
  have hB1:∀ w,‖w‖≤1→‖R1 w‖≤B*‖w‖^3:=
    real_vanishing_derivative_power_bound R1 R2 1 B 2 hB hd1 hr1 hB2
  have hB0:=real_vanishing_derivative_power_bound R0 R1 1 B 3 hB hd0 hr0 hB1 s (by simpa [Real.norm_eq_abs] using hs)
  have hh:=hB1 s (by simpa only [Real.norm_eq_abs] using hs)
  have he:deriv G s=G1 s:=(bernoulli_centered_cumulant_hasDerivAt h hp s).deriv
  change |R0 s|≤B*|s|^4 ∧ |deriv G s-D*s-k*s^2/2|≤B*|s|^3
  rw [he]
  exact ⟨by simpa only [Real.norm_eq_abs] using hB0,by simpa only [Real.norm_eq_abs] using hh⟩


end Actual

/-- Math Workspace anchor: h-69a19926e70ac5a6。真实 Bernoulli Legendre 三阶展开与 Gaussian 相对尾近似。 -/
def legendreAbsoluteConstant : ℝ :=
  let E:=Real.exp 1
  let M:=(E+1)*E^2
  M^2/2+M*(E^2+E+1)/6+E^5

/-- Math Workspace anchor: h-69a19926e70ac5a6。真实 Bernoulli Legendre 三阶展开与 Gaussian 相对尾近似。 -/
theorem legendre_absolute_constant_pos : 0<legendreAbsoluteConstant := by
  unfold legendreAbsoluteConstant
  positivity

/-- Math Workspace anchor: h-69a19926e70ac5a6。真实 Bernoulli Legendre 三阶展开与 Gaussian 相对尾近似。 -/
theorem matched_legendre_cubic_algebra_bound (D k a s G:ℝ)
    (hD:0<D) (hk:|k|≤D) (hs:|s|≤1) (hsa:|s|≤Real.exp 1*|a|)
    (hG:|G-D*s^2/2-k*s^3/6|≤Real.exp 1*D*|s|^4)
    (hG1:|D*a-D*s-k*s^2/2|≤Real.exp 1*D*|s|^3) :
    |s-a|≤(Real.exp 1+1)*(Real.exp 1)^2*|a|^2 ∧
    |D*a*s-G-(D*a^2/2-k*a^3/6)|≤legendreAbsoluteConstant*D*|a|^4 := by
  let E:=Real.exp 1
  let L:=E+1
  let M:=L*E^2
  let A:=|a|
  let S:=|s|
  let R:=G-D*s^2/2-k*s^3/6
  have hE:0<E:=Real.exp_pos _
  have hL:0≤L:=by unfold L;positivity
  have hM:0≤M:=by unfold M;positivity
  have hA:0≤A:=abs_nonneg _
  have hS:0≤S:=abs_nonneg _
  have hs3:S^3≤S^2:=by rw [pow_succ];simpa using mul_le_mul_of_nonneg_left hs (pow_nonneg hS 2)
  have hsk:|k*s^2/2|≤D*S^2/2:=by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk (pow_nonneg hS 2)) (by norm_num)
  have hds:D*|s-a|≤E*D*S^3+D*S^2/2:=by
    calc
      _=|D*(s-a)|:=by rw [abs_mul,abs_of_pos hD]
      _=|D*a-D*s|:=by rw [show D*(s-a)= -(D*a-D*s) by ring_nf,abs_neg]
      _≤|D*a-D*s-k*s^2/2|+|k*s^2/2|:=by
        have he:D*a-D*s=(D*a-D*s-k*s^2/2)+k*s^2/2:=by ring_nf
        conv_lhs => rw [he]
        exact abs_add_le _ _
      _≤_:=add_le_add hG1 hsk
  have hDelta:|s-a|≤L*S^2:=by
    have hb:E*D*S^3≤E*D*S^2:=mul_le_mul_of_nonneg_left hs3 (by positivity)
    apply le_of_mul_le_mul_left _ hD
    exact hds.trans (by unfold L; nlinarith [mul_nonneg hD.le (pow_nonneg hS 2)])
  have hDeltaA:|s-a|≤M*A^2:=by
    refine hDelta.trans ?_
    calc
      _≤L*(E*A)^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS hsa 2) hL
      _=_:=by unfold M;ring_nf
  have hmid:|s^2+s*a+a^2|≤(E^2+E+1)*A^2:=by
    calc
      _≤|s^2+s*a|+|a^2|:=abs_add_le _ _
      _≤|s^2|+|s*a|+|a^2|:=add_le_add (abs_add_le _ _) le_rfl
      _=S^2+S*A+A^2:=by simp only [abs_pow,abs_mul,S,A]
      _≤(E*A)^2+(E*A)*A+A^2:=add_le_add
        (add_le_add (pow_le_pow_left₀ hS hsa 2) (mul_le_mul_of_nonneg_right hsa hA)) le_rfl
      _=_:=by ring_nf
  have hcube:|s^3-a^3|≤M*(E^2+E+1)*A^4:=by
    rw [show s^3-a^3=(s-a)*(s^2+s*a+a^2) by ring_nf,abs_mul]
    calc
      _≤(M*A^2)*((E^2+E+1)*A^2):=mul_le_mul hDeltaA hmid (abs_nonneg _) (by positivity)
      _=_:=by ring_nf
  have hR:|R|≤E^5*D*A^4:=by
    calc
      _≤E*D*S^4:=hG
      _≤E*D*(E*A)^4:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS hsa 4) (by positivity)
      _=_:=by ring_nf
  have hTerm1:|D*(s-a)^2/2|≤(M^2/2)*D*A^4:=by
    rw [abs_div,abs_of_pos (by norm_num:(0:ℝ)<2),abs_mul,abs_of_pos hD,abs_pow]
    calc
      _≤D*(M*A^2)^2/2:=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hDeltaA 2) hD.le) (by norm_num)
      _=_:=by ring_nf
  have hTerm2:|k*(s^3-a^3)/6|≤(M*(E^2+E+1)/6)*D*A^4:=by
    rw [abs_div,abs_of_pos (by norm_num:(0:ℝ)<6),abs_mul]
    calc
      _≤D*(M*(E^2+E+1)*A^4)/6:=div_le_div_of_nonneg_right
        (mul_le_mul hk hcube (abs_nonneg _) hD.le) (by norm_num)
      _=_:=by ring_nf
  have he:D*a*s-G-(D*a^2/2-k*a^3/6)=
    -(D*(s-a)^2/2)-(k*(s^3-a^3)/6)-R:=by unfold R;ring_nf
  refine ⟨hDeltaA,?_⟩
  rw [he]
  calc
    _≤|-(D*(s-a)^2/2)-(k*(s^3-a^3)/6)|+|R|:=abs_sub _ _
    _≤|-(D*(s-a)^2/2)|+|k*(s^3-a^3)/6|+|R|:=add_le_add (abs_sub _ _) le_rfl
    _≤(M^2/2)*D*A^4+(M*(E^2+E+1)/6)*D*A^4+E^5*D*A^4:=by
      rw [abs_neg];exact add_le_add (add_le_add hTerm1 hTerm2) hR
    _=_:=by unfold legendreAbsoluteConstant M L E A;ring_nf


section Actual2
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-69a19926e70ac5a6。真实 Bernoulli Legendre 三阶展开与 Gaussian 相对尾近似。 -/
theorem bernoulli_matched_legendre_cubic (hp:Summable p) (e:ℤ) (he:e=1∨e= -1)
    (m:ℤ) (r:ℝ) (hr:0<r) (hr1:r≤1)
    (hD:0<(∑' j,bernoulliSpectralVariance p j)) (hz:0<signedModerateOffset p m e)
    (hm:bernoulliSignedCumulantFirst p (e:ℝ) r=signedModerateOffset p m e) :
    let D:=∑' j,bernoulliSpectralVariance p j
    let z:ℝ:=(m:ℝ)-(∑' j,p j)
    let a:=z/D
    let s:ℝ:=(e:ℝ)*r
    |s-a|≤(Real.exp 1+1)*(Real.exp 1)^2*|a|^2 ∧
    |bernoulliSaddleRate μ X p s m-(z^2/(2*D)-bernoulliThirdCumulant p*z^3/(6*D^3))|≤
      legendreAbsoluteConstant*|z|^4/D^3 := by
  dsimp only
  let D:=∑' j,bernoulliSpectralVariance p j
  let z:ℝ:=(m:ℝ)-(∑' j,p j)
  let a:=z/D
  let s:ℝ:=(e:ℝ)*r
  let k:=bernoulliThirdCumulant p
  let G:=bernoulliActualCenteredCumulant μ X p s
  let I:=bernoulliSaddleRate μ X p s m
  have hsa:|s|=r:=by unfold s;rw [abs_mul,(real_side_abs_square e he).1,one_mul,abs_of_pos hr]
  have ha:|a|=signedModerateOffset p m e/D:=by
    unfold a
    rw [abs_div,abs_of_pos hD]
    congr 1
    rw [←abs_of_pos hz]
    unfold signedModerateOffset z
    rw [abs_mul,(real_side_abs_square e he).1,one_mul]
  have hsb:|s|≤Real.exp 1*|a|:=by
    rw [hsa,ha]
    exact (moderate_matching_normalized_bounds h hp e he m r hr hr1 hD hz hm).1
  have hsm:|s|≤1:=by rw [hsa];exact hr1
  have hmatch:deriv (bernoulliActualCenteredCumulant μ X p) s=z:=
    bernoulli_moderate_matching_actual h hp e he m r hm
  have hk:|k|≤D:=bernoulli_third_cumulant_abs_bound h hp
  have hT:=bernoulli_real_cumulant_taylor h hp s hsm
  have hda:D*a=z:=by unfold a;field_simp [ne_of_gt (show 0<D from hD)]
  have hG1:|D*a-D*s-k*s^2/2|≤Real.exp 1*D*|s|^3:=by
    rw [hda,←hmatch]
    exact hT.2
  have hAlg:=matched_legendre_cubic_algebra_bound D k a s G hD hk hsm hsb hT.1 hG1
  refine ⟨hAlg.1,?_⟩
  have hrate:D*a*s-G=I:=by rw [hda];unfold I bernoulliSaddleRate z G;ring_nf
  have hquad:D*a^2/2-k*a^3/6=z^2/(2*D)-k*z^3/(6*D^3):=by
    unfold a
    field_simp [ne_of_gt (show 0<D from hD)]
  have hbound:legendreAbsoluteConstant*D*|a|^4=legendreAbsoluteConstant*|z|^4/D^3:=by
    unfold a
    rw [abs_div,abs_of_pos hD,div_pow]
    field_simp [ne_of_gt (show 0<D from hD)]
    unfold D
    ring_nf
  rw [hrate,hquad,hbound] at hAlg
  exact hAlg.2


end Actual2

section Family
variable {Ω:Type*} [MeasurableSpace Ω] (μ:ℝ→Measure Ω) [∀ c,IsProbabilityMeasure (μ c)]
variable (X:ℝ→ℕ→Ω→ℝ) (p:ℝ→ℕ→ℝ)
variable (h:∀ c,IndependentBernoulliSpectrum (μ c) (X c) (p c)) (hp:∀ c,Summable (p c))
include h hp

/-- Math Workspace anchor: h-36c8eec9d2a80d5f。真实 Bernoulli Legendre 三阶展开与 Gaussian 相对尾近似。 -/
theorem bernoulli_gaussian_moderate_exponent_limit (e:ℤ) (he:e=1∨e= -1) (m:ℝ→ℤ)
    (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
    (hzlarge:Tendsto (fun c=>signedModerateOffset (p c) (m c) e/
      Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)) atTop atTop)
    (hzsmall:Tendsto (fun c=>signedModerateOffset (p c) (m c) e/
      (∑' j,bernoulliSpectralVariance (p c) j)^(2/3:ℝ)) atTop (𝓝 0)) :
    let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
    let z:=fun c=>signedModerateOffset (p c) (m c) e
    let s:=fun c=>(e:ℝ)*moderateMatchingRadius (p c) (m c) e
    Tendsto (fun c=>z c/D c) atTop (𝓝 0) ∧
    Tendsto (fun c=>bernoulliSaddleRate (μ c) (X c) (p c) (s c) (m c)-
      z c^2/(2*D c)) atTop (𝓝 0) := by
  dsimp only
  let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
  let z:=fun c=>signedModerateOffset (p c) (m c) e
  let x:=fun c=>(m c:ℝ)-(∑' j,p c j)
  let r:=fun c=>moderateMatchingRadius (p c) (m c) e
  let s:=fun c=>(e:ℝ)*r c
  let k:=fun c=>bernoulliThirdCumulant (p c)
  let I:=fun c=>bernoulliSaddleRate (μ c) (X c) (p c) (s c) (m c)
  have hpos:∀ᶠ c in atTop,1≤D c ∧ 0<D c ∧ 0<z c:=by
    filter_upwards [hD.eventually_ge_atTop 1,hzlarge.eventually_ge_atTop 1] with c hcD hcz
    have hDp:0<D c:=by change 1≤D c at hcD;linarith
    have hd:0<Real.sqrt (D c):=Real.sqrt_pos.mpr hDp
    have hz':0<z c:=by
      have hb:1*Real.sqrt (D c)≤z c:=(le_div_iff₀ hd).mp hcz
      linarith
    exact ⟨hcD,hDp,hz'⟩
  have hsmall:Tendsto (fun c=>z c/D c) atTop (𝓝 0):=by
    apply squeeze_zero' (hpos.mono fun c hc=>div_nonneg hc.2.2.le hc.2.1.le) _ hzsmall
    filter_upwards [hpos] with c hc
    change z c/D c≤z c/(D c)^(2/3:ℝ)
    have hle:(D c)^(2/3:ℝ)≤D c:=by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hc.1 (by norm_num : (2/3:ℝ)≤1)
    exact div_le_div_of_nonneg_left hc.2.2.le (Real.rpow_pos_of_pos hc.2.1 _) hle
  have hCube:Tendsto (fun c=>z c^3/(D c)^2) atTop (𝓝 0):=by
    have hh:=hzsmall.pow 3
    rw [zero_pow (by decide : (3:ℕ)≠0)] at hh
    apply hh.congr'
    filter_upwards [hpos] with c hc
    change (z c/(D c)^(2/3:ℝ))^3=z c^3/(D c)^2
    have hpow:((D c)^(2/3:ℝ))^3=(D c)^2:=by
      calc
        _=((D c)^(2/3:ℝ))^(3:ℝ):=(Real.rpow_natCast _ 3).symm
        _=(D c)^((2/3:ℝ)*3):=(Real.rpow_mul hc.2.1.le _ _).symm
        _=_:=by rw [show (2/3:ℝ)*3=(2:ℝ) by norm_num];exact Real.rpow_natCast _ 2
    rw [div_pow,hpow]
  have hFourth:Tendsto (fun c=>z c^4/(D c)^3) atTop (𝓝 0):=by
    have hh:=hCube.mul hsmall
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hpos] with c hc
    field_simp [ne_of_gt hc.2.1]
  have hErrBound:Tendsto (fun c=>legendreAbsoluteConstant*(z c^4/(D c)^3)+(z c^3/(D c)^2)/6) atTop (𝓝 0):=by
    simpa using (hFourth.const_mul legendreAbsoluteConstant).add (hCube.div_const 6)
  have hmatch:=bernoulli_moderate_radius_eventual_match μ X p h hp e he m hD hsmall hzlarge
  have hRateBound:∀ᶠ c in atTop,|I c-z c^2/(2*D c)|≤
      legendreAbsoluteConstant*(z c^4/(D c)^3)+(z c^3/(D c)^2)/6:=by
    filter_upwards [hmatch] with c hc
    have hr:0<r c:=(moderate_matching_radius_pos_le_one (p c) (m c) e).1
    have hr1:r c≤1:=(moderate_matching_radius_pos_le_one (p c) (m c) e).2
    have hDp:0<D c:=hc.1
    have hz:0<z c:=hc.2.1
    have hR:|I c-(x c^2/(2*D c)-k c*x c^3/(6*D c^3))|≤legendreAbsoluteConstant*|x c|^4/D c^3:=
      (bernoulli_matched_legendre_cubic (h c) (hp c) e he (m c) (r c) hr hr1 hc.1 hc.2.1 hc.2.2).2
    have hab:|x c|=z c:=by
      rw [←abs_of_pos hz]
      unfold z signedModerateOffset x
      rw [abs_mul,(real_side_abs_square e he).1,one_mul]
    have hx2:x c^2=z c^2:=by rw [←hab,sq_abs]
    have hk:|k c|≤D c:=bernoulli_third_cumulant_abs_bound (h c) (hp c)
    have hC:|k c*x c^3/(6*D c^3)|≤z c^3/(6*D c^2):=by
      rw [abs_div,abs_of_pos (by positivity : 0<6*D c^3),abs_mul,abs_pow,hab]
      calc
        _≤D c*z c^3/(6*D c^3):=div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hk (pow_nonneg hz.le 3)) (by positivity)
        _=_:=by field_simp [ne_of_gt hDp]
    rw [hab,hx2] at hR
    calc
      _≤|I c-(z c^2/(2*D c)-k c*x c^3/(6*D c^3))|+
        |(z c^2/(2*D c)-k c*x c^3/(6*D c^3))-z c^2/(2*D c)|:=abs_sub_le _ _ _
      _≤legendreAbsoluteConstant*z c^4/D c^3+z c^3/(6*D c^2):=by
        rw [show z c^2/(2*D c)-k c*x c^3/(6*D c^3)-z c^2/(2*D c)=
          -(k c*x c^3/(6*D c^3)) by ring_nf,abs_neg]
        exact add_le_add hR hC
      _=_:=by ring_nf
  have hErr:Tendsto (fun c=>|I c-z c^2/(2*D c)|) atTop (𝓝 0):=
    squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) hRateBound hErrBound
  exact ⟨hsmall,tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hErr)⟩


/-- Math Workspace anchor: h-36c8eec9d2a80d5f。真实 Bernoulli Legendre 三阶展开与 Gaussian 相对尾近似。 -/
theorem bernoulli_source_gaussian_moderate_tail (e:ℤ) (he:e=1∨e= -1) (m:ℝ→ℤ)
    (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
    (hzlarge:Tendsto (fun c=>signedModerateOffset (p c) (m c) e/
      Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)) atTop atTop)
    (hzsmall:Tendsto (fun c=>signedModerateOffset (p c) (m c) e/
      (∑' j,bernoulliSpectralVariance (p c) j)^(2/3:ℝ)) atTop (𝓝 0)) :
    let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
    let z:=fun c=>signedModerateOffset (p c) (m c) e
    Tendsto (fun c=>bernoulliSideTail (μ c) (X c) (m c) e /
      (Real.sqrt (D c)/(z c*Real.sqrt (2*Real.pi))*Real.exp (-(z c^2/(2*D c))))) atTop (𝓝 1) := by
  dsimp only
  let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
  let z:=fun c=>signedModerateOffset (p c) (m c) e
  let s:=fun c=>(e:ℝ)*moderateMatchingRadius (p c) (m c) e
  let I:=fun c=>bernoulliSaddleRate (μ c) (X c) (p c) (s c) (m c)
  let Q:=fun c=>z c^2/(2*D c)
  let H:=fun c=>Real.sqrt (D c)/(z c*Real.sqrt (2*Real.pi))
  let P:=fun c=>bernoulliSideTail (μ c) (X c) (m c) e
  obtain ⟨hsmall,hErr⟩:=bernoulli_gaussian_moderate_exponent_limit μ X p h hp e he m hD hzlarge hzsmall
  have hmoderate:=bernoulli_source_moderate_multiplicative_tail μ X p h hp e he m hD hsmall hzlarge
  have hExp:Tendsto (fun c=>Real.exp (-(I c-Q c))) atTop (𝓝 1):=by
    simpa only [Real.exp_zero,neg_zero] using Real.continuous_exp.continuousAt.tendsto.comp hErr.neg
  have hlim:=hmoderate.mul hExp
  rw [mul_one] at hlim
  apply hlim.congr'
  filter_upwards [bernoulli_moderate_radius_eventual_match μ X p h hp e he m hD hsmall hzlarge] with c hc
  change P c/(H c*Real.exp (-I c))*Real.exp (-(I c-Q c))=P c/(H c*Real.exp (-Q c))
  rw [show -(I c-Q c)= -I c-(-Q c) by ring_nf,Real.exp_sub]
  have hDp:0<D c:=hc.1
  have hz:0<z c:=hc.2.1
  have hH:0<H c:=by unfold H;positivity
  field_simp [ne_of_gt hH,ne_of_gt (Real.exp_pos (-I c)),ne_of_gt (Real.exp_pos (-Q c))]

end Family
end MathLibrary.OpticalCoherence
