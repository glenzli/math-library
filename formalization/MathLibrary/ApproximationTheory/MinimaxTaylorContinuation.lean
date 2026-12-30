import MathLibrary.ApproximationTheory.AnalyticContinuationHolder
import MathLibrary.ApproximationTheory.CircleTaylorTruncation
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.MinimaxTaylorContinuation
open Set Filter Metric Complex Polynomial
open MathLibrary.ApproximationTheory.AnalyticContinuationHolder
open MathLibrary.ApproximationTheory.HadamardThreeCircles
open MathLibrary.ApproximationTheory.CircleFiniteIndistinguishable
open MathLibrary.ApproximationTheory.CircleTaylorAlias
open MathLibrary.ApproximationTheory.CircleTaylorNoise
open MathLibrary.ApproximationTheory.CircleTaylorTruncation
open scoped Topology ENNReal NNReal BigOperators
noncomputable section

def xM (M ε r R:ℝ):ℕ:=⌊vL M ε r R⌋₊
def xN (M ε r R:ℝ):ℕ:=xM M ε r R+1
def xC (r s R:ℝ):ℝ:=(1+(1-r/R)⁻¹)/(1-s/R)+(s/r)/(s/r-1)
def xRecover (N m:ℕ)(r:ℝ)(d:ℕ→ℂ):ℂ[X]:=
  ∑ k∈Finset.range (m+1),C (uEstimate N r d k)*X^k

theorem x_recover_eq (f:ℂ→ℂ)(N m:ℕ)(r:ℝ)(η:ℕ→ℂ):
    xRecover N m r (fun j=>f (uNode N r j)+η j)=wTrunc f N m r η:=rfl

theorem x_recover_congr (N m:ℕ)(r:ℝ)(d e:ℕ→ℂ)(h:∀ j<N,d j=e j):
    xRecover N m r d=xRecover N m r e:=by
  unfold xRecover
  apply Finset.sum_congr rfl
  intro k _hk
  apply congrArg (fun a:ℂ=>C a*X^k)
  unfold uEstimate
  apply congrArg (fun a:ℂ=>((N:ℂ)*(r:ℂ)^k)⁻¹*a)
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

theorem x_sizes {M ε r R:ℝ}(hM:0<M)(hε:0<ε)(hεM:ε<M)(hr:0<r)(hrR:r<R):
    (xM M ε r R:ℝ)≤vL M ε r R ∧ vL M ε r R<(xN M ε r R:ℝ) ∧
    (xN M ε r R:ℝ)≤vL M ε r R+1 ∧ 0<xN M ε r R:=by
  have hL:0<vL M ε r R:=(v_L_bounds hM hε hεM hr hrR).1
  have h1:((xM M ε r R:ℕ):ℝ)≤vL M ε r R:=Nat.floor_le hL.le
  have h2:vL M ε r R<(xM M ε r R:ℝ)+1:=Nat.lt_floor_add_one _
  exact ⟨h1,by simpa [xN] using h2,by simpa [xN] using add_le_add_right h1 1,by simp [xN]⟩

theorem x_radius {r s R:ℝ}(hr:0<r)(hrs:r<s)(hsR:s<R):
    0<r/R ∧ r/R<s/R ∧ s/R<1 ∧ 1<s/r:=by
  have hR:0<R:=hr.trans (hrs.trans hsR)
  exact ⟨div_pos hr hR,(div_lt_div_iff_of_pos_right hR).mpr hrs,
    (div_lt_one hR).mpr hsR,(one_lt_div hr).mpr hrs⟩

theorem x_sigma_rate {M ε r s R:ℝ}(hM:0<M)(hε:0<ε)(hεM:ε<M)(hr:0<r)(hrs:r<s)(hsR:s<R):
    M*(s/R)^(xN M ε r R)≤vRate M ε r s R:=by
  have hs:0<s:=hr.trans hrs
  have hR:0<R:=hs.trans hsR
  have hds:0<Real.log (R/s):=Real.log_pos ((one_lt_div hs).mpr hsR)
  obtain ⟨_,hN,_,_⟩:=x_sizes hM hε hεM hr (hrs.trans hsR)
  have he:vL M ε r R * Real.log (R/s)=cTheta r s R*Real.log (M/ε):=by
    unfold vL cTheta
    ring
  have hb:-(xN M ε r R:ℝ)*Real.log (R/s)≤-cTheta r s R*Real.log (M/ε):=by
    have H:=mul_le_mul_of_nonneg_right hN.le hds.le
    rw [he] at H
    linarith
  rw [v_power_eq hs hR,v_rate_exp hM hε]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) hM.le

theorem x_alpha_power {M ε r s R:ℝ}(_hM:0<M)(_hε:0<ε)(_hεM:ε<M)(hr:0<r)(hrs:r<s)(hsR:s<R):
    (r/R)^(xN M ε r R)≤(s/R)^(xN M ε r R) ∧
      (r/R)^(xN M ε r R)≤r/R:=by
  obtain ⟨ha,has,hσ,_⟩:=x_radius hr hrs hsR
  have hα:r/R<1:=has.trans hσ
  constructor
  · exact pow_le_pow_left₀ ha.le has.le _
  · rw [xN,pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ ha.le hα.le) ha.le).trans_eq (one_mul _)

theorem x_bias_rate {M ε r s R:ℝ}(hM:0<M)(hε:0<ε)(hεM:ε<M)(hr:0<r)(hrs:r<s)(hsR:s<R):
    let N:=xN M ε r R
    M/(1-s/R)*((s/R)^N+(r/R)^N/(1-(r/R)^N))≤
      ((1+(1-r/R)⁻¹)/(1-s/R))*vRate M ε r s R:=by
  dsimp only
  obtain ⟨ha,has,hσ,_⟩:=x_radius hr hrs hsR
  have hα:r/R<1:=has.trans hσ
  let N:=xN M ε r R
  let A:ℝ:=(r/R)^N
  let B:ℝ:=(s/R)^N
  let V:ℝ:=vRate M ε r s R
  obtain ⟨hAB,hAα⟩:=x_alpha_power hM hε hεM hr hrs hsR
  have hA1:0<1-A:=by dsimp [A] at *;linarith
  have ha1:0<1-r/R:=sub_pos.mpr hα
  have hB1:0<1-s/R:=sub_pos.mpr hσ
  have HV:0≤V:=by unfold V vRate;positivity
  have HB:M*B≤V:=x_sigma_rate hM hε hεM hr hrs hsR
  have HA:M*A≤V:=(mul_le_mul_of_nonneg_left hAB hM.le).trans HB
  have Hdiv:M*A/(1-A)≤V/(1-r/R):=by
    apply (div_le_div_iff₀ hA1 ha1).mpr
    exact (mul_le_mul_of_nonneg_right HA ha1.le).trans
      (mul_le_mul_of_nonneg_left (by dsimp [A] at *;linarith) HV)
  change M/(1-s/R)*(B+A/(1-A))≤((1+(1-r/R)⁻¹)/(1-s/R))*V
  calc
    _=(M*B+M*A/(1-A))/(1-s/R):=by ring
    _≤(V+V/(1-r/R))/(1-s/R):=div_le_div_of_nonneg_right (add_le_add HB Hdiv) hB1.le
    _=_:=by ring

theorem x_log_relation {r s R:ℝ}(hr:0<r)(hrs:r<s)(hsR:s<R):
    Real.log (s/r)=(1-cTheta r s R)*Real.log (R/r):=by
  have hs:0<s:=hr.trans hrs
  have hR:0<R:=hs.trans hsR
  have hd:0<Real.log (R/r):=Real.log_pos ((one_lt_div hr).mpr (hrs.trans hsR))
  unfold cTheta
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hd.ne',Real.log_div hs.ne' hr.ne',
    Real.log_div hR.ne' hr.ne',Real.log_div hR.ne' hs.ne']
  ring

theorem x_noise_exp {M ε r s R:ℝ}(hM:0<M)(hε:0<ε):
    ε*Real.exp ((1-cTheta r s R)*Real.log (M/ε))=vRate M ε r s R:=by
  calc
    _=Real.exp (Real.log ε)*Real.exp ((1-cTheta r s R)*Real.log (M/ε)):=by rw [Real.exp_log hε]
    _=Real.exp (Real.log M*(1-cTheta r s R)+Real.log ε*cTheta r s R):=by
      rw [←Real.exp_add,Real.log_div hM.ne' hε.ne']
      congr 1;ring
    _=_:=by unfold vRate;rw [Real.rpow_def_of_pos hM,Real.rpow_def_of_pos hε,←Real.exp_add]

theorem x_kappa_rate {M ε r s R:ℝ}(hM:0<M)(hε:0<ε)(hεM:ε<M)(hr:0<r)(hrs:r<s)(hsR:s<R):
    ε*(s/r)^(xN M ε r R)≤(s/r)*vRate M ε r s R:=by
  obtain ⟨_,_,_,hk⟩:=x_radius hr hrs hsR
  have hk0:0<s/r:=zero_lt_one.trans hk
  have hd:0<Real.log (R/r):=Real.log_pos ((one_lt_div hr).mpr (hrs.trans hsR))
  have hklog:0<Real.log (s/r):=Real.log_pos hk
  obtain ⟨_,_,hN,_⟩:=x_sizes hM hε hεM hr (hrs.trans hsR)
  have he:(vL M ε r R+1)*Real.log (s/r)=
      Real.log (s/r)+(1-cTheta r s R)*Real.log (M/ε):=by
    rw [add_mul,one_mul,x_log_relation hr hrs hsR]
    unfold vL
    field_simp [hd.ne']
    ring
  have H:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN hklog.le)
  rw [Real.exp_nat_mul,Real.exp_log hk0,he,Real.exp_add,Real.exp_log hk0] at H
  calc
    _≤ε*((s/r)*Real.exp ((1-cTheta r s R)*Real.log (M/ε))):=mul_le_mul_of_nonneg_left H hε.le
    _=(s/r)*(ε*Real.exp ((1-cTheta r s R)*Real.log (M/ε))):=by ring
    _=_:=by rw [x_noise_exp hM hε]

theorem x_noise_rate {M ε r s R:ℝ}(hM:0<M)(hε:0<ε)(hεM:ε<M)(hr:0<r)(hrs:r<s)(hsR:s<R):
    ε*((s/r)^(xN M ε r R)-1)/(s/r-1)≤(s/r)/(s/r-1)*vRate M ε r s R:=by
  have hk:1<s/r:=(x_radius hr hrs hsR).2.2.2
  have H:=x_kappa_rate hM hε hεM hr hrs hsR
  calc
    _≤(s/r*vRate M ε r s R)/(s/r-1):=
      div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hε.le).trans H) (by linarith)
    _=_:=by ring

/-- Math Workspace anchor: h-7334b0cb79e56583
给实际离散 Taylor 三项误差推导匹配上界：σ^N 和 α^N 由 M^(1−θ)ε^θ 控制，1−α^N≥1−α，噪声项由 κ^N 的上界控制；证明恰为 C(r,s,R)。 -/
theorem x_three_terms {M ε r s R:ℝ}(hM:0<M)(hε:0<ε)(hεM:ε<M)(hr:0<r)(hrs:r<s)(hsR:s<R):
    let N:=xN M ε r R
    M/(1-s/R)*((s/R)^N+(r/R)^N/(1-(r/R)^N))+
       ε*((s/r)^N-1)/(s/r-1)≤xC r s R*vRate M ε r s R:=by
  dsimp only
  unfold xC
  rw [add_mul]
  exact add_le_add (x_bias_rate hM hε hεM hr hrs hsR) (x_noise_rate hM hε hεM hr hrs hsR)

/-- Math Workspace anchor: h-88eef57569e4f6a3
真实均匀圆周 N=m+1 个带噪采样的离散 Taylor 恢复多项式，m=⌊log(M/ε)/log(R/r)⌋，实际次数≤m、闭盘误差三项式以及统一上界 C(r,s,R) M^(1−θ) ε^θ。 -/
theorem x_discrete_taylor {M ε r s R:ℝ}(hM:0<M)(hε:0<ε)(hεM:ε<M)(hr:0<r)(hrs:r<s)(hsR:s<R)
    (f:ℂ→ℂ)(hf:tClass M R f)(η:ℕ→ℂ)(hη:∀ j<xN M ε r R,‖η j‖≤ε):
    let m:=xM M ε r R
    let N:=xN M ε r R
    (xRecover N m r (fun j=>f (uNode N r j)+η j)).natDegree≤m ∧
    wErr f N m r s η≤M/(1-s/R)*((s/R)^N+(r/R)^N/(1-(r/R)^N))+
      ε*((s/r)^N-1)/(s/r-1) ∧
    wErr f N m r s η≤xC r s R*vRate M ε r s R:=by
  dsimp only
  have hs:0<s:=hr.trans hrs
  have hR:0<R:=hs.trans hsR
  obtain ⟨U,_,hU,hD⟩:=hf.1
  let RR:ℝ≥0:=⟨R,hR.le⟩
  have hd:DifferentiableOn ℂ f (closedBall 0 (RR:ℝ)):=hD.mono hU
  have H:=w_sup_simplified f (R:=RR) (show 0<RR from hR) hd M hf.2 hr
      (show r<(RR:ℝ) from hrs.trans hsR) hs.le (show s<(RR:ℝ) from hsR)
      (N:=xN M ε r R) (m:=xM M ε r R) (by simp [xN]) η ε hη
  change wErr f (xN M ε r R) (xM M ε r R) r s η≤M/(1-s/R)*
    ((s/R)^(xM M ε r R+1)+(r/R)^(xN M ε r R)/(1-(r/R)^(xN M ε r R)))+
    wNoiseBound ε s r (xM M ε r R) at H
  rw [w_noise_outside hr hrs] at H
  change wErr f (xN M ε r R) (xM M ε r R) r s η≤M/(1-s/R)*
      ((s/R)^(xN M ε r R)+(r/R)^(xN M ε r R)/(1-(r/R)^(xN M ε r R)))+
      ε*((s/r)^(xN M ε r R)-1)/(s/r-1) at H
  refine ⟨?_,H,H.trans (x_three_terms hM hε hεM hr hrs hsR)⟩
  rw [x_recover_eq]
  exact w_trunc_degree f _ _ _ η

theorem x_numeric_theta:cTheta (1/2) 1 2=1/2:=by
  unfold cTheta
  norm_num
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  norm_num
  field_simp [ne_of_gt (Real.log_pos (by norm_num:1<(2:ℝ)))]

theorem x_numeric_constants:
    (1:ℝ)/2/2=1/4 ∧ (1:ℝ)/2=1/2 ∧ (1:ℝ)/(1/2)=2 ∧
      xC (1/2) 1 2=20/3:=by norm_num [xC]

theorem x_numeric_rates {ε:ℝ}(hε:0≤ε):
    vRate 2 ε (1/2) 1 2=Real.sqrt (2*ε) ∧
      vLower 1 ε (1/2) 1 2=Real.sqrt ε/2 ∧
      xC (1/2) 1 2*vRate 1 ε (1/2) 1 2=(20/3)*Real.sqrt ε:=by
  have hC:xC (1/2) 1 2=20/3:=x_numeric_constants.2.2.2
  have hV:vRate 1 ε (1/2) 1 2=Real.sqrt ε:=by
    unfold vRate
    rw [x_numeric_theta,Real.one_rpow,one_mul,Real.sqrt_eq_rpow]
  refine ⟨?_,?_,?_⟩
  · unfold vRate
    rw [x_numeric_theta,show (1:ℝ)-1/2=1/2 by norm_num,Real.sqrt_eq_rpow,Real.mul_rpow (by norm_num:0≤(2:ℝ)) hε]
  · unfold vLower
    rw [hV]
    ring
  · rw [hC,hV]

theorem x_numeric_size:
    vL 1 (1/256) (1/2) 2=4 ∧ xM 1 (1/256) (1/2) 2=4 ∧ xN 1 (1/256) (1/2) 2=5:=by
  have H:vL 1 (1/256) (1/2) 2=4:=by
    unfold vL
    norm_num
    rw [show (256:ℝ)=4^4 by norm_num,Real.log_pow]
    norm_num
  refine ⟨H,?_,?_⟩
  · unfold xM
    rw [H]
    exact Nat.floor_natCast (R:=ℝ) 4
  · unfold xN xM
    rw [H]
    norm_num

/-- Math Workspace anchor: h-2fc897d3fc990bc9
固定 r=1/2,s=1,R=2,M=1 的 α=1/4、σ=1/2、κ=2、θ=1/2，真实条件稳定界 √(2ε)、下界 √ε/2 及离散上界 (20/3)√ε；ε=1/256 时 m=4,N=5。 -/
theorem x_numeric_actual (f g:ℂ→ℂ)(hf:tClass 1 2 f)(hg:tClass 1 2 g)
    {ε:ℝ}(hε:0<ε)(hε1:ε<1)(h:tErr f g (1/2)≤ENNReal.ofReal ε)
    (A:(sphere (0:ℂ) (1/2)→ℂ)→ℂ→ℂ)(η:ℕ→ℂ)(hη:∀ j<xN 1 ε (1/2) 2,‖η j‖≤ε):
    tErr f g 1≤ENNReal.ofReal (Real.sqrt (2*ε)) ∧
    ENNReal.ofReal (Real.sqrt ε/2)≤max
      (tErr (vMono 1 2 (vK 1 ε (1/2) 2)) (A 0) 1)
      (tErr (fun z=>-vMono 1 2 (vK 1 ε (1/2) 2) z) (A 0) 1) ∧
    wErr f (xN 1 ε (1/2) 2) (xM 1 ε (1/2) 2) (1/2) 1 η≤(20/3)*Real.sqrt ε:=by
  obtain ⟨hrate,hlow,hupper⟩:=x_numeric_rates hε.le
  constructor
  · have H:=v_holder (M:=1) (ε:=ε) (r:=1/2) (s:=1) (R:=2) (by norm_num) hε.le (by norm_num) (by norm_num) (by norm_num) f g hf hg h
    norm_num only [mul_one] at H
    rwa [hrate] at H
  · obtain ⟨_,_,_,_,h1,h2⟩:=v_indistinguishable (M:=1) (ε:=ε) (r:=1/2) (s:=1) (R:=2) (by norm_num) hε hε1 (by norm_num) (by norm_num) (by norm_num) A
    obtain ⟨_,_,H⟩:=x_discrete_taylor (M:=1) (ε:=ε) (r:=1/2) (s:=1) (R:=2) (by norm_num) hε hε1 (by norm_num) (by norm_num) (by norm_num) f hf η hη
    exact ⟨by simpa only [hlow] using h1.trans h2,by simpa only [hupper] using H⟩

end
end MathLibrary.ApproximationTheory.MinimaxTaylorContinuation
