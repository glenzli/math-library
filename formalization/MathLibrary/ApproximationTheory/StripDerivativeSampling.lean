import MathLibrary.ApproximationTheory.StripDifferentiationMinimax
import MathLibrary.ApproximationTheory.StripSamplingMinimax
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.StripDerivativeSampling
open MathLibrary.ApproximationTheory
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open MathLibrary.ApproximationTheory.StripSamplingMinimax
open MathLibrary.ApproximationTheory.StripMinimaxNoise
open MathLibrary.ApproximationTheory.StripStableDifferentiation
open MathLibrary.ApproximationTheory.StripDifferentiationMinimax
open scoped ENNReal ZMod
noncomputable section

def eAmp (M a:ℝ)(m r:ℕ):ℝ:=M*(m:ℝ)^r/Real.cosh ((m:ℝ)*a)
def eTerm (M a:ℝ)(m r:ℕ)(x:ℝ):ℂ:=
  (eAmp M a m r*Real.sin ((m:ℝ)*x+(r:ℝ)*(Real.pi/2)):ℝ)
def ePoint (m r:ℕ):ℝ:=(Real.pi/2-(r:ℝ)*(Real.pi/2))/m
def eRate (M a:ℝ)(m r:ℕ):ℝ:=M*(m:ℝ)^r*Real.exp (-(m:ℝ)*a)

theorem e_amp_nonneg {M a:ℝ}(hM:0≤M)(m r:ℕ):0≤eAmp M a m r:=by unfold eAmp;positivity

theorem e_amp_succ (M a:ℝ)(m r:ℕ):
    eAmp M a m (r+1)=eAmp M a m r*(m:ℝ):=by unfold eAmp;rw [pow_succ];ring

theorem e_sine_derivative (M a:ℝ)(m r:ℕ)(x:ℝ):
    HasDerivAt (eTerm M a m r) (eTerm M a m (r+1) x) x:=by
  have H:HasDerivAt (fun t:ℝ=>(m:ℝ)*t+(r:ℝ)*(Real.pi/2)) (m:ℝ) x:=by
    simpa using (((hasDerivAt_id x).const_mul (m:ℝ)).add_const ((r:ℝ)*(Real.pi/2)))
  have H':HasDerivAt (eTerm M a m r)
      ((eAmp M a m r*(Real.cos ((m:ℝ)*x+(r:ℝ)*(Real.pi/2))*(m:ℝ)):ℝ):ℂ) x:=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (H.sin.const_mul (eAmp M a m r))
  have he:eAmp M a m (r+1)*Real.sin ((m:ℝ)*x+((r+1:ℕ):ℝ)*(Real.pi/2))=
      eAmp M a m r*(Real.cos ((m:ℝ)*x+(r:ℝ)*(Real.pi/2))*(m:ℝ)):=by
    rw [e_amp_succ,Nat.cast_succ,
      show (m:ℝ)*x+((r:ℝ)+1)*(Real.pi/2)=((m:ℝ)*x+(r:ℝ)*(Real.pi/2))+Real.pi/2 by ring,
      Real.sin_add_pi_div_two]
    ring
  rw [←he] at H'
  exact H'

theorem e_deriv_eq (M a:ℝ)(m r:ℕ):
    iteratedDeriv r (fun x:ℝ=>zWitness M a m (x:ℂ))=eTerm M a m r:=by
  induction r with
  | zero =>
    funext x
    simp only [iteratedDeriv_zero,eTerm,eAmp,pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero,zWitness]
    rw [Complex.ofReal_mul,Complex.ofReal_sin,Complex.ofReal_mul,Complex.ofReal_natCast]
  | succ r ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    exact (e_sine_derivative M a m r x).deriv

theorem e_deriv_norm_point {M a:ℝ}(hM:0≤M)(m r:ℕ)(x:ℝ):
    ‖mDeriv r (zWitness M a m) x‖=eAmp M a m r*|Real.sin ((m:ℝ)*x+(r:ℝ)*(Real.pi/2))|:=by
  rw [mDeriv,e_deriv_eq,eTerm,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (e_amp_nonneg hM m r)]

theorem e_deriv_norm_le {M a:ℝ}(hM:0≤M)(m r:ℕ)(x:ℝ):
    ‖mDeriv r (zWitness M a m) x‖≤eAmp M a m r:=by
  rw [e_deriv_norm_point hM]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (e_amp_nonneg hM m r)).trans_eq (mul_one _)

theorem e_deriv_attained {M a:ℝ}(hM:0≤M){m:ℕ}(hm:0<m)(r:ℕ):
    ‖mDeriv r (zWitness M a m) (ePoint m r)‖=eAmp M a m r:=by
  rw [e_deriv_norm_point hM]
  have hmr:(m:ℝ)≠0:=by exact_mod_cast hm.ne'
  have H:(m:ℝ)*ePoint m r+(r:ℝ)*(Real.pi/2)=Real.pi/2:=by
    unfold ePoint
    field_simp [hmr]
    ring
  rw [H,Real.sin_pi_div_two,abs_one,mul_one]

/-- Math Workspace anchor: h-14f2b8ad5a8da1b4
g_m 的真 r 阶导数=缩放后的 sin(mx+rπ/2)，其真实实轴最大模 M m^r/cosh(ma) 由显式实点达到；实际先验闭带范数 M，双曲余弦≤exp(ma) 导出指数下界。 -/
theorem e_norm_exact {M a:ℝ}(hM:0≤M){m:ℕ}(hm:0<m)(r:ℕ):
    mNorm r (zWitness M a m)=ENNReal.ofReal (eAmp M a m r):=by
  apply le_antisymm
  · unfold mNorm
    exact iSup_le (fun x=>ENNReal.ofReal_le_ofReal (e_deriv_norm_le hM m r x))
  · have H:=le_iSup (fun x:ℝ=>ENNReal.ofReal ‖mDeriv r (zWitness M a m) x‖) (ePoint m r)
    rw [e_deriv_attained hM hm] at H
    exact H

theorem e_cosh_exp {a:ℝ}(ha:0≤a)(m:ℕ):Real.cosh ((m:ℝ)*a)≤Real.exp ((m:ℝ)*a):=by
  rw [z_cosh_factor]
  have hm:0≤(m:ℝ)*a:=by positivity
  have H:Real.exp (-2*((m:ℝ)*a))≤1:=Real.exp_le_one_iff.mpr (by linarith)
  have he:0≤Real.exp ((m:ℝ)*a):=(Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left H he]

theorem e_exponential_lower {M a:ℝ}(hM:0≤M)(ha:0≤a)(m r:ℕ):
    eRate M a m r≤eAmp M a m r:=by
  unfold eRate eAmp
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (Real.cosh_pos _) (e_cosh_exp ha m)

theorem e_prior_exact {M a:ℝ}(hM:0≤M)(ha:0<a){m:ℕ}(hm:0<m):
    pClass M a (zWitness M a m) ∧ yNorm (zWitness M a m) a=ENNReal.ofReal M:=by
  refine ⟨z_class hM ha m,?_⟩
  rw [z_exact_norm hM ha.le hm]
  have H:zNormValue M a a m=M:=by unfold zNormValue;field_simp [(Real.cosh_pos _).ne']
  rw [H]

theorem e_grid_zero {m:ℕ}[NeZero (2*m)](hm:0<m)(M a:ℝ)(j:ZMod (2*m)):
    zWitness M a m (sampleAngle j:ℂ)=0:=z_zero_grid hm M a j.val

theorem e_zero_data {m:ℕ}[NeZero (2*m)](hm:0<m)(M a:ℝ):
    gObs (zWitness M a m) (0:ZMod (2*m)→ℂ)=0 ∧
    gObs (fun z=>-zWitness M a m z) (0:ZMod (2*m)→ℂ)=0:=by
  constructor <;> funext j <;> simp [gObs,e_grid_zero hm]

/-- Math Workspace anchor: h-eb3b8f6968be83a3
实际 N=2m 偶数网格无噪数据下，对任意实轴 r 阶导数估计算法，最坏误差≥M m^r exp(−ma)，且精确正弦两点见证给出更强 M m^r/cosh(ma)，任意非负噪声仍成立。 -/
theorem e_sampling_lower {M a δ:ℝ}(hM:0≤M)(ha:0<a)(hδ:0≤δ){m:ℕ}[NeZero (2*m)](hm:0<m)(r:ℕ):
    ENNReal.ofReal (eAmp M a m r)≤mMinimax M a δ r (2*m) ∧
    ENNReal.ofReal (eRate M a m r)≤mMinimax M a δ r (2*m):=by
  let f:=zWitness M a m
  have hf:pClass M a f:=(e_prior_exact hM ha hm).1
  have H:=e_zero_data hm M a
  have hs:gObs f (0:ZMod (2*m)→ℂ)=gObs (fun z=>-f z) 0:=H.1.trans H.2.symm
  obtain ⟨_,h⟩:=m_ambiguity (r:=r) f hf 0 0 (fun _=>by simpa using hδ) (fun _=>by simpa using hδ) hs
  have he:mNorm r f=ENNReal.ofReal (eAmp M a m r):=e_norm_exact hM hm r
  rw [he] at h
  exact ⟨h,(ENNReal.ofReal_le_ofReal (e_exponential_lower hM ha.le m r)).trans h⟩

theorem e_noiseless_lower {M a:ℝ}(hM:0≤M)(ha:0<a){m:ℕ}[NeZero (2*m)](hm:0<m)(r:ℕ):
    ENNReal.ofReal (M*(m:ℝ)^r*Real.exp (-(m:ℝ)*a))≤mMinimax M a 0 r (2*m):=
  (e_sampling_lower hM ha le_rfl hm r).2

end
end MathLibrary.ApproximationTheory.StripDerivativeSampling
