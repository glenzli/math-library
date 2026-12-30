import MathLibrary.ApproximationTheory.HadamardThreeCircles
import MathLibrary.ApproximationTheory.CircleFiniteIndistinguishable
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.AnalyticContinuationHolder
open Set Filter Metric Complex
open MathLibrary.ApproximationTheory.HadamardThreeCircles
open MathLibrary.ApproximationTheory.CircleFiniteIndistinguishable
open MathLibrary.ApproximationTheory.LejaAnalytic
open scoped Topology ENNReal
noncomputable section

def vL (M ε r R:ℝ):ℝ:=Real.log (M/ε)/Real.log (R/r)
def vK (M ε r R:ℝ):ℕ:=⌈vL M ε r R⌉₊
def vMono (M R:ℝ)(k:ℕ)(z:ℂ):ℂ:=(M:ℂ)*(z/(R:ℂ))^k
def vRate (M ε r s R:ℝ):ℝ:=M^(1-cTheta r s R)*ε^(cTheta r s R)
def vLower (M ε r s R:ℝ):ℝ:=(s/R)*vRate M ε r s R
def vCircleData (r:ℝ)(f:ℂ→ℂ)(z:sphere (0:ℂ) r):ℂ:=f z.val

theorem v_err_iff {B:ℝ}(hB:0≤B)(f g:ℂ→ℂ)(s:ℝ):
    tErr f g s≤ENNReal.ofReal B ↔ ∀ z∈closedBall (0:ℂ) s,‖f z-g z‖≤B:=by
  constructor
  · intro h z hz
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp ((t_err_at _ _ _ _ hz).trans h)
  · intro h
    unfold tErr
    exact iSup_le (fun z=>ENNReal.ofReal_le_ofReal (h z.val z.property))

theorem v_holder {M ε r s R:ℝ}(hM:0≤M)(hε:0≤ε)(hr:0<r)(hrs:r<s)(hsR:s<R)
    (f g:ℂ→ℂ)(hf:tClass M R f)(hg:tClass M R g)
    (he:tErr f g r≤ENNReal.ofReal ε):
    tErr f g s≤ENNReal.ofReal (vRate (2*M) ε r s R):=by
  let F:ℂ→ℂ:=fun z=>f z-g z
  obtain ⟨U,_,hU,hdf⟩:=hf.1
  obtain ⟨V,_,hV,hdg⟩:=hg.1
  have hd:DifferentiableOn ℂ F (closedBall 0 R):=(hdf.mono hU).sub (hdg.mono hV)
  have hs:0<s:=hr.trans hrs
  obtain ⟨_,z,hz,hm,_⟩:=c_circle_max hs.le hsR.le F hd
  have HB:aM F s≤ε^(cTheta r s R)*(2*M)^(1-cTheta r s R):=by
    rw [←hm]
    exact c_nonnegative_bound hr hrs hsR F hd hε (by positivity)
      (fun w hw=>(v_err_iff hε f g r).mp he w (sphere_subset_closedBall hw))
      (fun w hw=>(norm_sub_le _ _).trans (by have h1:=hf.2 w (sphere_subset_closedBall hw);have h2:=hg.2 w (sphere_subset_closedBall hw); change ‖f w‖+‖g w‖≤2*M;linarith)) z hz
  refine (v_err_iff (by unfold vRate;positivity) f g s).mpr ?_
  intro w hw
  have H:‖F w‖≤aM F s:=c_disk_bound hs.le hsR.le F hd w hw
  simpa only [F,vRate,mul_comm] using H.trans HB

theorem v_L_bounds {M ε r R:ℝ}(_hM:0<M)(hε:0<ε)(hεM:ε<M)(hr:0<r)(hrR:r<R):
    0<vL M ε r R ∧ vL M ε r R≤(vK M ε r R:ℝ) ∧
    (vK M ε r R:ℝ)<vL M ε r R+1:=by
  have hL:0<vL M ε r R:=div_pos (Real.log_pos ((one_lt_div hε).mpr hεM))
    (Real.log_pos ((one_lt_div hr).mpr hrR))
  exact ⟨hL,Nat.le_ceil _,Nat.ceil_lt_add_one hL.le⟩

theorem v_log_frac {x R:ℝ}(hx:0<x)(hR:0<R):
    Real.log (x/R)=-Real.log (R/x):=by
  rw [Real.log_div hx.ne' hR.ne',Real.log_div hR.ne' hx.ne'];ring

theorem v_power_eq {x R:ℝ}(hx:0<x)(hR:0<R)(k:ℕ):
    (x/R)^k=Real.exp (-(k:ℝ)*Real.log (R/x)):=by
  rw [←Real.exp_log (div_pos hx hR),←Real.exp_nat_mul]
  rw [v_log_frac hx hR]
  congr 1; ring

theorem v_inner_power {M ε r R:ℝ}(hM:0<M)(hε:0<ε)(hεM:ε<M)(hr:0<r)(hrR:r<R):
    M*(r/R)^(vK M ε r R)≤ε:=by
  have hR:0<R:=hr.trans hrR
  have hd:0<Real.log (R/r):=Real.log_pos ((one_lt_div hr).mpr hrR)
  obtain ⟨_,hL,_⟩:=v_L_bounds hM hε hεM hr hrR
  have H:Real.log (M/ε)≤(vK M ε r R:ℝ)*Real.log (R/r):=(div_le_iff₀ hd).mp hL
  rw [v_power_eq hr hR]
  have he:Real.exp (-Real.log (M/ε))=ε/M:=by
    rw [Real.exp_neg,Real.exp_log (div_pos hM hε),inv_div]
  have Hexp:=Real.exp_le_exp.mpr (show -(vK M ε r R:ℝ)*Real.log (R/r)≤-Real.log (M/ε) by linarith)
  rw [he] at Hexp
  calc
    _≤M*(ε/M):=mul_le_mul_of_nonneg_left Hexp hM.le
    _=ε:=by field_simp

theorem v_rate_exp {M ε r s R:ℝ}(hM:0<M)(hε:0<ε):
    vRate M ε r s R=M*Real.exp (-cTheta r s R*Real.log (M/ε)):=by
  calc
    vRate M ε r s R=Real.exp (Real.log M*(1-cTheta r s R)+Real.log ε*cTheta r s R):=by
      unfold vRate
      rw [Real.rpow_def_of_pos hM,Real.rpow_def_of_pos hε,←Real.exp_add]
    _=Real.exp (Real.log M)*Real.exp (-cTheta r s R*Real.log (M/ε)):=by
      rw [←Real.exp_add,Real.log_div hM.ne' hε.ne']
      congr 1; ring
    _=_:=by rw [Real.exp_log hM]

theorem v_outer_power {M ε r s R:ℝ}(hM:0<M)(hε:0<ε)(hεM:ε<M)(hr:0<r)(hrs:r<s)(hsR:s<R):
    vLower M ε r s R≤M*(s/R)^(vK M ε r R):=by
  have hs:0<s:=hr.trans hrs
  have hR:0<R:=hs.trans hsR
  have hd:0<Real.log (R/r):=Real.log_pos ((one_lt_div hr).mpr (hrs.trans hsR))
  have hslog:0<Real.log (R/s):=Real.log_pos ((one_lt_div hs).mpr hsR)
  obtain ⟨_,_,hK⟩:=v_L_bounds hM hε hεM hr (hrs.trans hsR)
  have h0:-(vL M ε r R+1)*Real.log (R/s)≤-(vK M ε r R:ℝ)*Real.log (R/s):=by
    nlinarith [mul_le_mul_of_nonneg_right hK.le hslog.le]
  have hE:-(vL M ε r R+1)*Real.log (R/s)=
      -Real.log (R/s)+(-cTheta r s R*Real.log (M/ε)):=by
    unfold vL cTheta
    field_simp [hd.ne']
    ring
  rw [hE] at h0
  have H:=Real.exp_le_exp.mpr h0
  rw [Real.exp_add,←v_log_frac hs hR,Real.exp_log (div_pos hs hR)] at H
  rw [vLower,v_rate_exp hM hε,v_power_eq hs hR]
  calc
    _=M*((s/R)*Real.exp (-cTheta r s R*Real.log (M/ε))):=by ring
    _≤_:=mul_le_mul_of_nonneg_left H hM.le

theorem v_mono_norm {M R:ℝ}(hM:0≤M)(hR:0<R)(k:ℕ)(z:ℂ):
    ‖vMono M R k z‖=M*(‖z‖/R)^k:=by
  rw [vMono,norm_mul,norm_pow,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hM,abs_of_pos hR]

theorem v_mono_bound {M R s:ℝ}(hM:0≤M)(hR:0<R)(k:ℕ)(z:ℂ)(hz:z∈closedBall (0:ℂ) s):
    ‖vMono M R k z‖≤M*(s/R)^k:=by
  have hZ:‖z‖≤s:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  rw [v_mono_norm hM hR]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hR.le)
    (div_le_div_of_nonneg_right hZ hR.le) k) hM

theorem v_class {M R:ℝ}(hM:0≤M)(hR:0<R)(k:ℕ):
    tClass M R (vMono M R k) ∧ tClass M R (fun z=>-vMono M R k z):=by
  have h:Differentiable ℂ (vMono M R k):=(differentiable_const (M:ℂ)).mul ((differentiable_id.div_const (R:ℂ)).pow k)
  have H:∀ z∈closedBall (0:ℂ) R,‖vMono M R k z‖≤M:=by
    intro z hz
    simpa [div_self hR.ne'] using v_mono_bound hM hR k z hz
  exact ⟨⟨⟨univ,isOpen_univ,subset_univ _,h.differentiableOn⟩,H⟩,
    ⟨⟨univ,isOpen_univ,subset_univ _,h.neg.differentiableOn⟩,fun z hz=>by simpa only [norm_neg] using H z hz⟩⟩

theorem v_mono_exact {M R s:ℝ}(hM:0≤M)(hR:0<R)(hs:0≤s)(k:ℕ):
    tErr (vMono M R k) (fun _=>0) s=ENNReal.ofReal (M*(s/R)^k):=by
  have hz:(s:ℂ)∈closedBall (0:ℂ) s:=by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  apply le_antisymm
  · exact (v_err_iff (by positivity) _ _ _).mpr (fun z hz=>by simpa only [sub_zero] using v_mono_bound hM hR k z hz)
  · have H:=t_err_at (vMono M R k) (fun _=>0) s (s:ℂ) hz
    simpa [v_mono_norm hM hR,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] using H

theorem v_mono_pair {M R s:ℝ}(hM:0≤M)(hR:0<R)(hs:0≤s)(k:ℕ):
    tErr (vMono M R k) (fun z=>-vMono M R k z) s=ENNReal.ofReal (2*(M*(s/R)^k)):=by
  have H:∀ z:ℂ,‖vMono M R k z- -vMono M R k z‖=2*‖vMono M R k z‖:=by
    intro z
    rw [show vMono M R k z- -vMono M R k z=2*vMono M R k z by ring,norm_mul]
    norm_num
  have hz:(s:ℂ)∈closedBall (0:ℂ) s:=by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  apply le_antisymm
  · refine (v_err_iff (by positivity) _ _ _).mpr ?_
    intro z hz
    rw [H]
    exact mul_le_mul_of_nonneg_left (v_mono_bound hM hR k z hz) (by norm_num)
  · have h:=t_err_at (vMono M R k) (fun z=>-vMono M R k z) s (s:ℂ) hz
    change ENNReal.ofReal ‖vMono M R k (s:ℂ)- -vMono M R k (s:ℂ)‖≤_ at h
    rwa [H,v_mono_norm hM hR,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] at h

theorem v_two_max {M R s:ℝ}(hM:0≤M)(hR:0<R)(hs:0≤s)(k:ℕ)(g:ℂ→ℂ):
    ENNReal.ofReal (M*(s/R)^k)≤max (tErr (vMono M R k) g s)
      (tErr (fun z=>-vMono M R k z) g s):=by
  let z:ℂ:=(s:ℂ)
  have hz:z∈closedBall (0:ℂ) s:=by simp [z,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  apply t_max_of_sum (by positivity)
  have H:2*(M*(s/R)^k)≤‖vMono M R k z-g z‖+‖-vMono M R k z-g z‖:=by
    have hh:=norm_sub_le (vMono M R k z-g z) (-vMono M R k z-g z)
    rw [show vMono M R k z-g z-(-vMono M R k z-g z)=2*vMono M R k z by ring,norm_mul,
      v_mono_norm hM hR] at hh
    norm_num [z,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] at hh
    exact hh
  calc
    _≤ENNReal.ofReal (‖vMono M R k z-g z‖+‖-vMono M R k z-g z‖):=ENNReal.ofReal_le_ofReal H
    _=ENNReal.ofReal ‖vMono M R k z-g z‖+ENNReal.ofReal ‖-vMono M R k z-g z‖:=
       ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _≤_:=add_le_add (t_err_at _ _ _ _ hz) (t_err_at (fun z=>-vMono M R k z) g _ _ hz)

/-- Math Workspace anchor: h-fc0c6f509161d1a3
真实全纯先验类在闭圆盘的实际一致误差满足条件 Hölder 界 (2M)^(1−θ) ε^θ。用 k=⌈log(M/ε)/log(R/r)⌉ 构造 ±M(z/R)^k；整圈零数据可来自二者，任意确定恢复在 D_s 最坏误差至少 M(s/R)^k≥(s/R)M^(1−θ)ε^θ。 -/
theorem v_indistinguishable {M ε r s R:ℝ}(hM:0<M)(hε:0<ε)(hεM:ε<M)(hr:0<r)(hrs:r<s)(hsR:s<R)
    (A:(sphere (0:ℂ) r→ℂ)→ℂ→ℂ):
    let k:=vK M ε r R
    let p:=vMono M R k
    let n:=fun z=>-p z
    tClass M R p ∧ tClass M R n ∧
    (∀ z:sphere (0:ℂ) r,‖vCircleData r p z-0‖=M*(r/R)^k ∧ ‖vCircleData r n z-0‖=M*(r/R)^k) ∧
    M*(r/R)^k≤ε ∧
    ENNReal.ofReal (vLower M ε r s R)≤ENNReal.ofReal (M*(s/R)^k) ∧
    ENNReal.ofReal (M*(s/R)^k)≤max (tErr p (A 0) s) (tErr n (A 0) s):=by
  dsimp only
  have hR:0<R:=hr.trans (hrs.trans hsR)
  obtain ⟨hp,hn⟩:=v_class hM.le hR (vK M ε r R)
  refine ⟨hp,hn,?_,v_inner_power hM hε hεM hr (hrs.trans hsR),
    ENNReal.ofReal_le_ofReal (v_outer_power hM hε hεM hr hrs hsR),
    v_two_max hM.le hR (hr.trans hrs).le _ (A 0)⟩
  intro z
  have hz:‖z.val‖=r:=by simpa only [Metric.mem_sphere,dist_zero_right] using z.property
  simp [vCircleData,v_mono_norm hM.le hR,hz]

theorem v_gap {A C M θ β:ℝ}(hA:0<A)(hC:0≤C)(hM:0<M)(hβ:θ<β):
    ∃ ε:ℝ,0<ε ∧ ε<M ∧ C*ε^β<A*ε^θ:=by
  have hd:0<β-θ:=sub_pos.mpr hβ
  let b:ℝ:=(A/(C+1))^(1/(β-θ))
  have hb:0<b:=Real.rpow_pos_of_pos (by positivity) _
  let ε:=min (M/2) (b/2)
  have hε:0<ε:=lt_min (by linarith) (by linarith)
  have hεM:ε<M:=(min_le_left _ _).trans_lt (by linarith)
  have hεb:ε<b:=(min_le_right _ _).trans_lt (by linarith)
  have hbpow:b^(β-θ)=A/(C+1):=by
    dsimp [b]
    rw [←Real.rpow_mul (by positivity),show 1/(β-θ)*(β-θ)=1 by field_simp [hd.ne'],Real.rpow_one]
  have H:=Real.rpow_lt_rpow hε.le hεb hd
  rw [hbpow,lt_div_iff₀ (by positivity : 0<C+1)] at H
  have H':C*ε^(β-θ)<A:=by nlinarith [Real.rpow_pos_of_pos hε (β-θ)]
  refine ⟨ε,hε,hεM,?_⟩
  rw [show ε^β=ε^θ*ε^(β-θ) by rw [←Real.rpow_add hε];congr 1;ring]
  calc
    _=C*ε^(β-θ)*ε^θ:=by ring
    _<_:=mul_lt_mul_of_pos_right H' (Real.rpow_pos_of_pos hε θ)

theorem v_no_higher_algorithm {M r s R β C:ℝ}(hM:0<M)(hr:0<r)(hrs:r<s)(hsR:s<R)
    (hβ:cTheta r s R<β)(hC:0≤C)(A:ℝ→(sphere (0:ℂ) r→ℂ)→ℂ→ℂ):
    ∃ ε:ℝ,0<ε ∧ ε<M ∧ ∃ f:ℂ→ℂ,tClass M R f ∧
      (∀ z:sphere (0:ℂ) r,‖vCircleData r f z-0‖≤ε) ∧
      ENNReal.ofReal (C*ε^β)<tErr f (A ε 0) s:=by
  have hs:0<s:=hr.trans hrs
  have hR:0<R:=hs.trans hsR
  let a:ℝ:=(s/R)*M^(1-cTheta r s R)
  have ha:0<a:=by unfold a;positivity
  obtain ⟨ε,hε,hεM,hgap⟩:=v_gap ha hC hM hβ
  obtain ⟨hp,hn,hdata,hi,hlo,hmax⟩:=v_indistinguishable hM hε hεM hr hrs hsR (A ε)
  have hgap':C*ε^β<vLower M ε r s R:=by
    rw [vLower,vRate,←mul_assoc]
    exact hgap
  have hstrict:ENNReal.ofReal (C*ε^β)<ENNReal.ofReal (vLower M ε r s R):=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hgap'
  have H:=hstrict.trans_le (hlo.trans hmax)
  refine ⟨ε,hε,hεM,?_⟩
  rw [lt_max_iff] at H
  rcases H with H|H
  · exact ⟨_,hp,fun z=>(hdata z).1.le.trans hi,H⟩
  · exact ⟨_,hn,fun z=>(hdata z).2.le.trans hi,H⟩

/-- Math Workspace anchor: h-6d25047339058262
在固定 M,r,s,R 下，对任意 β>θ 任意 C≥0 和任何可依噪声精度选择的算法族，存在允许噪声精度及真实先验函数、零观测使 Cε^β 上界失败。同样真实先验中存在一对函数使其内盘误差≤δ、外盘误差>Cδ^β。 -/
theorem v_no_higher_holder {M r s R β C:ℝ}(hM:0<M)(hr:0<r)(hrs:r<s)(hsR:s<R)
    (hβ:cTheta r s R<β)(hC:0≤C):
    ∃ δ:ℝ,0<δ ∧ ∃ f g:ℂ→ℂ,tClass M R f ∧ tClass M R g ∧
      tErr f g r≤ENNReal.ofReal δ ∧ ENNReal.ofReal (C*δ^β)<tErr f g s:=by
  have hs:0<s:=hr.trans hrs
  have hR:0<R:=hs.trans hsR
  let a:ℝ:=2*((s/R)*M^(1-cTheta r s R))
  have ha:0<a:=by unfold a;positivity
  obtain ⟨ε,hε,hεM,hgap⟩:=v_gap ha (show 0≤C*2^β by positivity) hM hβ
  let k:=vK M ε r R
  obtain ⟨hp,hn⟩:=v_class hM.le hR k
  refine ⟨2*ε,by positivity,vMono M R k,fun z=>-vMono M R k z,hp,hn,?_,?_⟩
  · rw [v_mono_pair hM.le hR hr.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (v_inner_power hM hε hεM hr (hrs.trans hsR)) (by norm_num))
  · rw [v_mono_pair hM.le hR hs.le]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hε.le,←mul_assoc]
    have H:C*2^β*ε^β<2*vLower M ε r s R:=by
      have hEq:a*ε^(cTheta r s R)=2*vLower M ε r s R:=by unfold a vLower vRate;ring
      rwa [hEq] at hgap
    exact H.trans_le (mul_le_mul_of_nonneg_left (v_outer_power hM hε hεM hr hrs hsR) (by norm_num))

end
end MathLibrary.ApproximationTheory.AnalyticContinuationHolder
