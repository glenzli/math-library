import MathLibrary.ApproximationTheory.StripMinimaxNoise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.StripSamplingMinimax
open Set Filter Metric Complex
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open MathLibrary.ApproximationTheory.StripMinimaxNoise
open scoped Topology ENNReal
noncomputable section

def zWitness (M a:ℝ)(m:ℕ)(z:ℂ):ℂ:=(M/Real.cosh ((m:ℝ)*a):ℝ)*Complex.sin ((m:ℂ)*z)
def zPoint (m:ℕ)(c:ℝ):ℂ:=((Real.pi/(2*m):ℝ):ℂ)+(c:ℂ)*I
def zNormValue (M a c:ℝ)(m:ℕ):ℝ:=M*Real.cosh ((m:ℝ)*c)/Real.cosh ((m:ℝ)*a)
def zRate (M a b:ℝ)(m:ℕ):ℝ:=M*Real.exp (-m*(a-b):ℝ)

theorem z_sin_sq_expand (x y:ℝ):
    ‖Complex.sin ((x:ℂ)+(y:ℂ)*I)‖^2=
       Real.sin x^2*Real.cosh y^2+Real.cos x^2*Real.sinh y^2:=by
  rw [Complex.sq_norm,Complex.sin_add_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cosh,
    ←Complex.ofReal_cos,←Complex.ofReal_sinh,←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.normSq_apply]
  simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.sin_ofReal_re,Complex.cos_ofReal_re,Complex.sinh_ofReal_re]
  ring

theorem z_sin_sq (x y:ℝ):
    ‖Complex.sin ((x:ℂ)+(y:ℂ)*I)‖^2=Real.sin x^2+Real.sinh y^2:=by
  rw [z_sin_sq_expand,Real.cosh_sq]
  calc
    _=Real.sin x^2+(Real.sin x^2+Real.cos x^2)*Real.sinh y^2:=by ring
    _=_:=by rw [Real.sin_sq_add_cos_sq,one_mul]

theorem z_sin_sq_general (z:ℂ):
    ‖Complex.sin z‖^2=Real.sin z.re^2+Real.sinh z.im^2:=by
  simpa only [Complex.re_add_im] using z_sin_sq z.re z.im

theorem z_sin_bound {c:ℝ}(hc:0≤c)(z:ℂ)(hz:|z.im|≤c):
    ‖Complex.sin z‖≤Real.cosh c:=by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos c).le).mp
  rw [z_sin_sq_general]
  calc
    _≤1+Real.sinh z.im^2:=add_le_add (Real.sin_sq_le_one (x:=z.re)) le_rfl
    _=Real.cosh z.im^2:=(Real.cosh_sq' _).symm
    _≤Real.cosh c^2:=pow_le_pow_left₀ (Real.cosh_pos _).le
      (Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg hc])) _

theorem z_scaled_sin_bound {c:ℝ}(hc:0≤c)(m:ℕ)(z:ℂ)(hz:z∈pClosed c):
    ‖Complex.sin ((m:ℂ)*z)‖≤Real.cosh ((m:ℝ)*c):=by
  apply z_sin_bound (by positivity)
  have hz':|z.im|≤c:=hz
  simp only [Complex.natCast_im,Complex.natCast_re,Complex.mul_im,zero_mul,add_zero,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg m:0≤(m:ℝ))]
  exact mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg m)

theorem z_point_rect {m:ℕ}(hm:0<m){c:ℝ}(hc:0≤c):zPoint m c∈yRect c:=by
  have hmr:0<(m:ℝ):=by exact_mod_cast hm
  have hm1:1≤(m:ℝ):=by exact_mod_cast hm
  simp only [zPoint,yRect,mem_reProdIm,add_re,add_im,ofReal_re,ofReal_im,mul_I_re,mul_I_im,neg_zero,
    add_zero,zero_add,mem_Icc]
  refine ⟨⟨by positivity,?_⟩,by linarith,le_rfl⟩
  apply (div_le_iff₀ (by positivity:0<(2:ℝ)*m)).mpr
  calc
    Real.pi=Real.pi*1:=by ring
    _≤Real.pi*(4*(m:ℝ)):=mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
    _=2*Real.pi*(2*m):=by ring

theorem z_point_sin {m:ℕ}(hm:0<m)(c:ℝ):‖Complex.sin ((m:ℂ)*zPoint m c)‖=Real.cosh ((m:ℝ)*c):=by
  have hmc:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne'
  have he:(m:ℂ)*zPoint m c=((Real.pi/2:ℝ):ℂ)+(((m:ℝ)*c:ℝ):ℂ)*I:=by
    unfold zPoint
    push_cast
    field_simp [hmc]
  rw [he]
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).mp
  rw [z_sin_sq,Real.sin_pi_div_two,one_pow,Real.cosh_sq']

theorem z_norm_point {M a c:ℝ}(hM:0≤M)(hc:0≤c)(m:ℕ)(z:ℂ)(hz:z∈pClosed c):
    ‖zWitness M a m z‖≤zNormValue M a c m:=by
  have hC:0<Real.cosh ((m:ℝ)*a):=Real.cosh_pos _
  unfold zWitness zNormValue
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hM hC.le)]
  calc
    _≤M/Real.cosh ((m:ℝ)*a)*Real.cosh ((m:ℝ)*c):=
      mul_le_mul_of_nonneg_left (z_scaled_sin_bound hc m z hz) (div_nonneg hM hC.le)
    _=_:=by ring

theorem z_norm_attained {M a c:ℝ}(hM:0≤M){m:ℕ}(hm:0<m):
    ‖zWitness M a m (zPoint m c)‖=zNormValue M a c m:=by
  have hC:0<Real.cosh ((m:ℝ)*a):=Real.cosh_pos _
  unfold zWitness zNormValue
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hM hC.le),z_point_sin hm]
  ring

/-- Math Workspace anchor: h-ce75b8350080ca4f
实际复正弦模平方展开恰等于 sin²x+sinh²y，缩放后闭带模最大值 cosh(mc) 由 z=π/(2m)+ic 达到；真实目标范数双曲余弦商与指数因子相等且下界 M e^{−m(a−b)}。 -/
theorem z_exact_norm {M a c:ℝ}(hM:0≤M)(hc:0≤c){m:ℕ}(hm:0<m):
    yNorm (zWitness M a m) c=ENNReal.ofReal (zNormValue M a c m):=by
  apply le_antisymm
  · unfold yNorm
    apply iSup_le
    intro z
    exact ENNReal.ofReal_le_ofReal (z_norm_point hM hc m z.val (y_rect_closed le_rfl z.property))
  · have H:=y_norm_at (zWitness M a m) c ⟨zPoint m c,z_point_rect hm hc⟩
    change ENNReal.ofReal ‖zWitness M a m (zPoint m c)‖≤_ at H
    rwa [z_norm_attained hM hm] at H

theorem z_class {M a:ℝ}(hM:0≤M)(ha:0<a)(m:ℕ):
    pClass M a (zWitness M a m):=by
  have hD:Differentiable ℂ (zWitness M a m):=by unfold zWitness Complex.sin;fun_prop
  refine ⟨hD.differentiableOn,hD.continuous.continuousOn,?_,?_⟩
  · intro z _
    change (M/Real.cosh ((m:ℝ)*a):ℝ)*Complex.sin ((m:ℂ)*(z+(2*Real.pi:ℝ)))=
      (M/Real.cosh ((m:ℝ)*a):ℝ)*Complex.sin ((m:ℂ)*z)
    rw [show (m:ℂ)*(z+(2*Real.pi:ℝ))=(m:ℂ)*z+((m:ℤ):ℂ)*(2*Real.pi) by push_cast;ring,
      Complex.sin_add_int_mul_two_pi]
  · intro z hz
    have H:=z_norm_point (a:=a) hM ha.le m z hz
    have he:zNormValue M a a m=M:=by unfold zNormValue;field_simp [ne_of_gt (Real.cosh_pos _)]
    rwa [he] at H

theorem z_prior_norm {M a:ℝ}(hM:0≤M)(ha:0<a){m:ℕ}(hm:0<m):
    yNorm (zWitness M a m) a=ENNReal.ofReal M:=by
  rw [z_exact_norm hM ha.le hm]
  have he:zNormValue M a a m=M:=by unfold zNormValue;field_simp [ne_of_gt (Real.cosh_pos _)]
  rw [he]

theorem z_zero_grid {m:ℕ}(hm:0<m)(M a:ℝ)(j:ℕ):
    zWitness M a m (qGrid (2*m) j:ℂ)=0:=by
  have hmc:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne'
  unfold zWitness
  have he:(m:ℂ)*(qGrid (2*m) j:ℂ)=(j:ℂ)*Real.pi:=by
    unfold qGrid
    push_cast
    field_simp [hmc]
  rw [he,Complex.sin_nat_mul_pi,mul_zero]

theorem z_cosh_factor (x:ℝ):Real.cosh x=Real.exp x*(1+Real.exp (-2*x))/2:=by
  have he:Real.exp x*Real.exp (-2*x)=Real.exp (-x):=by rw [←Real.exp_add,show x+ -2*x= -x by ring]
  rw [Real.cosh_eq,mul_add,mul_one,he]

theorem z_ratio_exact (M a b:ℝ)(m:ℕ):
    zNormValue M a b m=zRate M a b m*
      ((1+Real.exp (-2*(m:ℝ)*b))/(1+Real.exp (-2*(m:ℝ)*a))):=by
  unfold zNormValue zRate
  rw [z_cosh_factor,z_cosh_factor]
  have he:Real.exp (-(m:ℝ)*(a-b))=Real.exp ((m:ℝ)*b)/Real.exp ((m:ℝ)*a):=by
    rw [←Real.exp_sub]
    congr 1;ring
  rw [he,show -2*((m:ℝ)*b)= -2*(m:ℝ)*b by ring,show -2*((m:ℝ)*a)= -2*(m:ℝ)*a by ring]
  field_simp [Real.exp_ne_zero _,ne_of_gt (by positivity:0<1+Real.exp (-2*(m:ℝ)*a))]

theorem z_ratio_lower {M a b:ℝ}(hM:0≤M)(hba:b≤a)(m:ℕ):
    zRate M a b m≤zNormValue M a b m:=by
  rw [z_ratio_exact]
  have H:Real.exp (-2*(m:ℝ)*a)≤Real.exp (-2*(m:ℝ)*b):=by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hba (Nat.cast_nonneg m:0≤(m:ℝ))]
  have hR:1≤(1+Real.exp (-2*(m:ℝ)*b))/(1+Real.exp (-2*(m:ℝ)*a)):=
    (one_le_div (by positivity)).mpr (by linarith)
  exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hR (by unfold zRate;positivity))

/-- Math Workspace anchor: h-65b928bbb62e105b
实际归一正弦 g_m=M sin(mz)/cosh(ma) 为开带解析且闭带连续的周期函数，源带真实范数正好 M；有限偶数网格全零，闭目标带精确范数 M cosh(mb)/cosh(ma)≥M e^{−m(a−b)}。对所有 δ≥0，真实 minimax 不低于该值。 -/
theorem z_sampling_lower {M a b δ:ℝ}(hM:0≤M)(hb:0<b)(hba:b<a)(hδ:0≤δ)
    {m:ℕ}(hm:0<m):
    ENNReal.ofReal (zNormValue M a b m)≤yMinimax M a b δ (2*m) ∧
    ENNReal.ofReal (zRate M a b m)≤yMinimax M a b δ (2*m):=by
  let f:=zWitness M a m
  have ha:0<a:=hb.trans hba
  have hf:pClass M a f:=z_class hM ha m
  have hs:yObserve (2*m) f 0=yObserve (2*m) (fun z=>-f z) 0:=by
    funext j
    have H:f (qGrid (2*m) j.val:ℂ)=0:=z_zero_grid hm M a j.val
    simp [yObserve,H]
  obtain ⟨_,h⟩:=y_ambiguity hb.le hba.le f hf (0:Fin (2*m)→ℂ) (0:Fin (2*m)→ℂ)
    (fun _=>by simpa using hδ) (fun _=>by simpa using hδ) hs
  rw [show yNorm f b=ENNReal.ofReal (zNormValue M a b m) from z_exact_norm hM hb.le hm] at h
  exact ⟨h,(ENNReal.ofReal_le_ofReal (z_ratio_lower hM hba.le m)).trans h⟩

end
end MathLibrary.ApproximationTheory.StripSamplingMinimax
