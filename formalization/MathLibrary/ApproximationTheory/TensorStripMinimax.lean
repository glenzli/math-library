import MathLibrary.ApproximationTheory.TensorStripRate
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.TensorStripMinimax
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open MathLibrary.ApproximationTheory.TensorStripCoefficient
open MathLibrary.ApproximationTheory.TensorStripSeries
open MathLibrary.ApproximationTheory.TensorStripTrapezoid
open MathLibrary.ApproximationTheory.TensorStripRate
open Set MeasureTheory Filter Function
open scoped BigOperators ENNReal
noncomputable section

abbrev SAlg {d:ℕ}(N:Fin d→ℕ):=(WGridIndex N→ℂ)→ℂ
def sObserve {d:ℕ}(N:Fin d→ℕ)(f:(Fin d→ℂ)→ℂ)(e:WGridIndex N→ℂ):WGridIndex N→ℂ:=
  fun j=>f (fun i=>(wGrid N j i:ℂ))+e j
def sWorst {d:ℕ}(M:ℝ)(a:Fin d→ℝ)(δ:ℝ)(N:Fin d→ℕ)(A:SAlg N):ℝ≥0∞:=
  ⨆ f:{f:(Fin d→ℂ)→ℂ // uClass M a f},⨆ e:{e:WGridIndex N→ℂ // ∀ j,‖e j‖≤δ},
    ENNReal.ofReal ‖A (sObserve N f.val e.val)-vIntegral f.val‖
def sMinimax {d:ℕ}(M:ℝ)(a:Fin d→ℝ)(δ:ℝ)(N:Fin d→ℕ):ℝ≥0∞:=
  ⨅ A:SAlg N,sWorst M a δ N A
def sAmp (M a:ℝ)(N:ℕ):ℝ:=M/(1+Real.cosh (a*N))
def sLocal (M a:ℝ)(N:ℕ)(z:ℂ):ℂ:=(sAmp M a N:ℂ)*(1-Complex.cos ((N:ℂ)*z))
def sWitness {d:ℕ}(M:ℝ)(a:Fin d→ℝ)(N:Fin d→ℕ)(i:Fin d)(z:Fin d→ℂ):ℂ:=
  sLocal M (a i) (N i) (z i)

theorem s_neg_class {d:ℕ}{M:ℝ}{a:Fin d→ℝ}(f:(Fin d→ℂ)→ℂ)(hf:uClass M a f):
    uClass M a (fun z=>-f z):=by
  refine ⟨hf.1.neg,hf.2.1.neg,?_,?_⟩
  · intro z hz i
    change -f (Function.update z i (z i+(2*Real.pi:ℝ)))=-f z
    rw [hf.2.2.1 z hz i]
  · intro z hz
    rw [norm_neg]
    exact hf.2.2.2 z hz

theorem s_const_class {d:ℕ}{M:ℝ}(a:Fin d→ℝ)(c:ℂ)(hc:‖c‖≤M):
    uClass M a (fun _=>c):=⟨differentiableOn_const c,continuousOn_const,by simp,fun _ _=>hc⟩

theorem s_integral_neg {d:ℕ}(f:(Fin d→ℂ)→ℂ):
    vIntegral (fun z=>-f z)=-vIntegral f:=by
  unfold vIntegral
  rw [integral_neg]
  simp [Complex.real_smul]

theorem s_integral_const {d:ℕ}(c:ℂ):vIntegral (fun _ :Fin d→ℂ=>c)=c:=by
  unfold vIntegral
  rw [setIntegral_const,MeasureTheory.measureReal_def,(u_box_volume d).1]
  change ((1/(2*Real.pi)^d:ℝ):ℂ)*((((2*Real.pi)^d:ℝ):ℂ)*c)=c
  rw [←mul_assoc,←Complex.ofReal_mul]
  have hc:(2*Real.pi)^d≠0:=pow_ne_zero _ Real.two_pi_pos.ne'
  rw [one_div,inv_mul_cancel₀ hc,Complex.ofReal_one,one_mul]

theorem s_integral_slice {n:ℕ}(i:Fin (n+1))(g:ℂ→ℂ)(hg:Continuous g):
    vIntegral (fun z:Fin (n+1)→ℂ=>g (z i))=qI g:=by
  let G:(Fin (n+1)→ℝ)→ℂ:=fun x=>g (x i:ℂ)
  have hG:Continuous G:=hg.comp (Complex.continuous_ofReal.comp (continuous_apply i))
  have hs:IntegrableOn G (uBox (n+1)):=hG.continuousOn.integrableOn_compact
    (by unfold uBox;exact isCompact_Icc)
  unfold vIntegral qI
  change (1/(2*Real.pi)^(n+1):ℝ) • (∫ x in uBox (n+1),G x)=_
  rw [u_fubini i G hs]
  have he:∀ (X:Fin n→ℝ) (t:ℝ),G (i.insertNth t X)=g (t:ℂ):=by
    intro X t
    simp [G]
  simp_rw [he]
  rw [setIntegral_const,MeasureTheory.measureReal_def,(u_box_volume n).1]
  let I:ℂ:=∫ t:ℝ in 0..2*Real.pi,g (t:ℂ)
  change ((1/(2*Real.pi)^(n+1):ℝ):ℂ)*((((2*Real.pi)^n:ℝ):ℂ)*I)=((1/(2*Real.pi):ℝ):ℂ)*I
  rw [←mul_assoc,←Complex.ofReal_mul]
  congr 2
  rw [pow_succ]
  field_simp [Real.two_pi_pos.ne']

theorem s_worst_at {d:ℕ}{M:ℝ}{a:Fin d→ℝ}{δ:ℝ}{N:Fin d→ℕ}(A:SAlg N)
    (f:(Fin d→ℂ)→ℂ)(hf:uClass M a f)(e:WGridIndex N→ℂ)(he:∀ j,‖e j‖≤δ):
    ENNReal.ofReal ‖A (sObserve N f e)-vIntegral f‖≤sWorst M a δ N A:=by
  unfold sWorst
  exact le_iSup_of_le ⟨f,hf⟩ (le_iSup_of_le ⟨e,he⟩ le_rfl)

theorem s_two_max (v w:ℂ):‖w‖≤max ‖v-w‖ ‖v+w‖:=by
  have H:‖w+w‖≤‖v-w‖+‖v+w‖:=by
    calc
      _=‖(w-v)+(v+w)‖:=by congr 1;ring
      _≤‖w-v‖+‖v+w‖:=norm_add_le _ _
      _=_:=by rw [norm_sub_rev w v]
  rw [←two_mul,norm_mul,Complex.norm_ofNat] at H
  linarith [le_max_left ‖v-w‖ ‖v+w‖,le_max_right ‖v-w‖ ‖v+w‖]

theorem s_ambiguity {d:ℕ}{M:ℝ}{a:Fin d→ℝ}{δ:ℝ}{N:Fin d→ℕ}
    (f:(Fin d→ℂ)→ℂ)(hf:uClass M a f)(e e':WGridIndex N→ℂ)(he:∀ j,‖e j‖≤δ)
    (he':∀ j,‖e' j‖≤δ)(hs:sObserve N f e=sObserve N (fun z=>-f z) e'):
    (∀ A:SAlg N,ENNReal.ofReal ‖vIntegral f‖≤sWorst M a δ N A) ∧
    ENNReal.ofReal ‖vIntegral f‖≤sMinimax M a δ N:=by
  have H:∀ A:SAlg N,ENNReal.ofReal ‖vIntegral f‖≤sWorst M a δ N A:=by
    intro A
    have H1:=s_worst_at A f hf e he
    have H2:=s_worst_at A (fun z=>-f z) (s_neg_class f hf) e' he'
    rw [←hs,s_integral_neg,sub_neg_eq_add] at H2
    have Hmax:=ENNReal.ofReal_le_ofReal (s_two_max (A (sObserve N f e)) (vIntegral f))
    rw [ENNReal.ofReal_max] at Hmax
    exact Hmax.trans (max_le H1 H2)
  exact ⟨H,le_iInf H⟩

theorem s_noise_lower {d:ℕ}{M δ:ℝ}(hδ:0≤δ)(hδM:δ≤M)(a:Fin d→ℝ)(N:Fin d→ℕ):
    (∀ A:SAlg N,ENNReal.ofReal δ≤sWorst M a δ N A) ∧
    ENNReal.ofReal δ≤sMinimax M a δ N:=by
  let f:(Fin d→ℂ)→ℂ:=fun _=>(δ:ℂ)
  have hf:uClass M a f:=s_const_class a _ (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ] using hδM)
  have hn:‖(δ:ℂ)‖=δ:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
  have hs:sObserve N f (fun _=>-(δ:ℂ))=sObserve N (fun z=>-f z) (fun _=>(δ:ℂ)):=by
    funext j
    simp [sObserve,f]
  have H:=s_ambiguity f hf (fun _=>-(δ:ℂ)) (fun _=>(δ:ℂ)) (by intro j;rw [norm_neg,hn])
      (by intro j;rw [hn]) hs
  have hv:vIntegral f=(δ:ℂ):=s_integral_const _
  simpa only [hv,hn] using H

theorem s_amp_nonneg {M a:ℝ}(hM:0≤M)(N:ℕ):0≤sAmp M a N:=by
  unfold sAmp
  exact div_nonneg hM (by linarith [Real.cosh_pos (a*N)])

theorem s_amp_lower {M a:ℝ}(hM:0≤M)(ha:0<a)(N:ℕ):
    M/2*Real.exp (-(a*N))≤sAmp M a N:=by
  have hA:0≤a*N:=by positivity
  have hh:Real.cosh (a*N)≤Real.exp (a*N):=by
    rw [Real.cosh_eq]
    have h:=Real.exp_le_exp.mpr (show -(a*N)≤a*N by linarith)
    linarith
  have hp:0<1+Real.cosh (a*N):=by linarith [Real.cosh_pos (a*N)]
  have hb:1+Real.cosh (a*N)≤2*Real.exp (a*N):=by linarith [Real.one_le_exp hA]
  unfold sAmp
  rw [Real.exp_neg,show M/2*(Real.exp (a*N))⁻¹=M/(2*Real.exp (a*N)) by ring]
  exact div_le_div_of_nonneg_left hM hp hb

theorem s_local_entire (M a:ℝ)(N:ℕ):Differentiable ℂ (sLocal M a N):=by
  unfold sLocal
  simp_rw [q_cos_eq]
  exact (differentiable_const _).mul ((differentiable_const _).sub (((q_mode_entire _).add (q_mode_entire _)).div_const _))

theorem s_local_periodic (M a:ℝ)(N:ℕ)(z:ℂ):sLocal M a N (z+(2*Real.pi:ℝ))=sLocal M a N z:=by
  simp only [sLocal,q_cos_eq,p_exp_periodic]

theorem s_witness_class {d:ℕ}{M:ℝ}{a:Fin d→ℝ}(hM:0≤M)(ha:∀ i,0<a i)(N:Fin d→ℕ)(i:Fin d):
    uClass M a (sWitness M a N i):=by
  have hD:Differentiable ℂ (sWitness M a N i):=(s_local_entire M (a i) (N i)).comp
    (differentiable_apply i)
  refine ⟨hD.differentiableOn,hD.continuous.continuousOn,?_,?_⟩
  · intro z _ j
    unfold sWitness
    by_cases hj:i=j
    · subst j
      rw [Function.update_self,s_local_periodic]
    · rw [Function.update_of_ne hj]
  · intro z hz
    change ‖sLocal M (a i) (N i) (z i)‖≤M
    have H:=q_cos_norm (ha i) (N i) (z i) (show z i∈pClosed (a i) from hz i)
    have hAmp:=s_amp_nonneg (a:=a i) hM (N i)
    rw [sLocal,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hAmp]
    have hn:‖1-Complex.cos ((N i:ℂ)*z i)‖≤1+Real.cosh (a i*N i):=
      (norm_sub_le _ _).trans (by simpa only [norm_one] using add_le_add_right H (1:ℝ))
    refine (mul_le_mul_of_nonneg_left hn hAmp).trans_eq ?_
    unfold sAmp
    have hh:0<1+Real.cosh (a i*N i):=by linarith [Real.cosh_pos (a i*N i)]
    field_simp

theorem s_witness_zero_grid {d:ℕ}{N:Fin d→ℕ}(hN:∀ i,0<N i)(M:ℝ)(a:Fin d→ℝ)
    (i:Fin d)(j:WGridIndex N):sWitness M a N i (fun t=>(wGrid N j t:ℂ))=0:=by
  have hphase:(N i:ℂ)*(wGrid N j i:ℂ)=((((j i:ℕ):ℝ)*(2*Real.pi):ℝ):ℂ):=by
    unfold wGrid qGrid
    push_cast
    have hNC:(N i:ℂ)≠0:=Nat.cast_ne_zero.mpr (hN i).ne'
    field_simp [hNC]
  rw [sWitness,sLocal,hphase,←Complex.ofReal_cos,Real.cos_nat_mul_two_pi]
  simp

theorem s_local_integral {M a:ℝ}{N:ℕ}(hN:0<N):qI (sLocal M a N)=(sAmp M a N:ℂ):=by
  have hc:qI (fun z:ℂ=>Complex.cos ((N:ℂ)*z))=0:=by
    have he:(fun z:ℂ=>Complex.cos ((N:ℂ)*z))=
        fun z=>(1/2:ℂ)*(pExp (N:ℤ) z+pExp (-(N:ℤ)) z):=by
      funext z
      rw [q_cos_eq]
      ring
    have hNI:(N:ℤ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
    rw [he,qI_mul,qI_add _ _ (q_mode_entire _).continuous (q_mode_entire _).continuous,
      q_mode_coeff_zero hNI,q_mode_coeff_zero (neg_ne_zero.mpr hNI)]
    simp
  have h1:qI (fun _=>1)=1:=by
    rw [qI,intervalIntegral.integral_const,sub_zero]
    change ((1/(2*Real.pi):ℝ):ℂ)*(((2*Real.pi:ℝ):ℂ)*(1:ℂ))=1
    rw [←mul_assoc,←Complex.ofReal_mul,one_div,inv_mul_cancel₀ Real.two_pi_pos.ne',Complex.ofReal_one,one_mul]
  have hsub:qI (fun z=>1-Complex.cos ((N:ℂ)*z))=qI (fun _=>1)-qI (fun z=>Complex.cos ((N:ℂ)*z)):=by
    unfold qI
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (show IntervalIntegrable (fun x:ℝ=>Complex.cos ((N:ℂ)*(x:ℂ))) volume 0 (2*Real.pi) from
        (show Continuous (fun x:ℝ=>Complex.cos ((N:ℂ)*(x:ℂ))) by fun_prop).intervalIntegrable _ _)]
    simp [Complex.real_smul,mul_sub]
  unfold sLocal
  rw [qI_mul,hsub,h1,hc,sub_zero,mul_one]

theorem s_witness_integral {n:ℕ}{N:Fin (n+1)→ℕ}(hN:∀ i,0<N i)(M:ℝ)(a:Fin (n+1)→ℝ)
    (i:Fin (n+1)):vIntegral (sWitness M a N i)=(sAmp M (a i) (N i):ℂ):=by
  unfold sWitness
  rw [s_integral_slice i _ (s_local_entire _ _ _).continuous,s_local_integral (hN i)]

theorem s_dir_lower {n:ℕ}{M δ:ℝ}{a:Fin (n+1)→ℝ}(hδ:0≤δ)(hδM:δ≤M)
    (ha:∀ i,0<a i)(N:Fin (n+1)→ℕ)(hN:∀ i,0<N i)(i:Fin (n+1)):
    (∀ A:SAlg N,ENNReal.ofReal (sAmp M (a i) (N i))≤sWorst M a δ N A) ∧
    ENNReal.ofReal (sAmp M (a i) (N i))≤sMinimax M a δ N:=by
  have hM:=hδ.trans hδM
  let f:=sWitness M a N i
  have hf:=s_witness_class hM ha N i
  have hs:sObserve N f 0=sObserve N (fun z=>-f z) 0:=by
    funext j
    simp [sObserve,f,s_witness_zero_grid hN M a i j]
  have H:=s_ambiguity f hf 0 0 (by intro j;simpa using hδ) (by intro j;simpa using hδ) hs
  have hI:vIntegral f=(sAmp M (a i) (N i):ℂ):=s_witness_integral hN M a i
  simpa only [hI,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (s_amp_nonneg hM (N i))] using H

theorem s_lower {n:ℕ}{M δ:ℝ}{a:Fin (n+1)→ℝ}(hδ:0≤δ)(hδM:δ≤M)
    (ha:∀ i,0<a i)(N:Fin (n+1)→ℕ)(hN:∀ i,0<N i):
    (∀ A:SAlg N,ENNReal.ofReal ((1/2:ℝ)*max δ (M*Real.exp (-rMin a N)))≤sWorst M a δ N A) ∧
    ENNReal.ofReal ((1/2:ℝ)*max δ (M*Real.exp (-rMin a N)))≤sMinimax M a δ N:=by
  obtain ⟨i,_,hi⟩:=Finset.exists_mem_eq_inf' (s:=(Finset.univ:Finset (Fin (n+1))))
    Finset.univ_nonempty (wScale a N)
  change rMin a N=a i*N i at hi
  have hD:=s_dir_lower hδ hδM ha N hN i
  have hN0:=s_noise_lower hδ hδM a N
  have hA:=s_amp_lower (hδ.trans hδM) (ha i) (N i)
  have hL:(1/2:ℝ)*max δ (M*Real.exp (-rMin a N))≤max δ (sAmp M (a i) (N i)):=by
    rw [hi,mul_max_of_nonneg _ _ (by norm_num)]
    apply max_le
    · linarith [le_max_left δ (sAmp M (a i) (N i))]
    · exact (by linarith only [hA,le_max_right δ (sAmp M (a i) (N i))])
  have H:∀ A:SAlg N,ENNReal.ofReal ((1/2:ℝ)*max δ (M*Real.exp (-rMin a N)))≤sWorst M a δ N A:=by
    intro A
    refine (ENNReal.ofReal_le_ofReal hL).trans ?_
    rw [ENNReal.ofReal_max]
    exact max_le (hN0.1 A) (hD.1 A)
  exact ⟨H,le_iInf H⟩

theorem s_upper {n:ℕ}{M δ:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i)(N:Fin (n+1)→ℕ)(hN:∀ i,0<N i):
    sMinimax M a δ N≤ENNReal.ofReal ((1+rC (n+1) (rQ0 a))*max δ (M*Real.exp (-rMin a N))):=by
  unfold sMinimax
  refine (iInf_le _ (wMean N)).trans ?_
  unfold sWorst
  apply iSup_le
  intro f
  apply iSup_le
  intro e
  apply ENNReal.ofReal_le_ofReal
  have H:=r_noisy_rate ha f.val f.property N hN δ e.val e.property
  have hc:0≤rC (n+1) (rQ0 a):=by
    obtain ⟨hq0,hq01⟩:=r_q0_lt_one ha
    have hd:0<1-rQ0 a:=by linarith
    unfold rC
    apply Finset.sum_nonneg
    intro k _
    positivity
  have H1:=mul_le_mul_of_nonneg_left (le_max_right δ (M*Real.exp (-rMin a N))) hc
  change ‖wMean N (fun j=>f.val (fun i=>(wGrid N j i:ℂ))+e.val j)-vIntegral f.val‖≤_
  linarith [H,H1,le_max_left δ (M*Real.exp (-rMin a N))]

/-- Math Workspace anchor: h-cf9e16d9ed2cf498
真实有限张量数据、任意非线性算法输出复积分、真实先验及噪声 supremum 与全算法 infimum；±δ 常数和真实方向余弦 g_i/−g_i 相同零观测，模界、归一积分、精确 M/(1+cosh(a_iN_i)) 下界；选择最慢方向，得到固定网格半倍联合 max 下界与原 (1+C) max 上界。 -/
theorem s_minimax {n:ℕ}{M δ:ℝ}{a:Fin (n+1)→ℝ}(hδ:0≤δ)(hδM:δ≤M)
    (ha:∀ i,0<a i)(N:Fin (n+1)→ℕ)(hN:∀ i,0<N i):
    ENNReal.ofReal ((1/2:ℝ)*max δ (M*Real.exp (-rMin a N)))≤sMinimax M a δ N ∧
    sMinimax M a δ N≤ENNReal.ofReal ((1+rC (n+1) (rQ0 a))*max δ (M*Real.exp (-rMin a N))):=
  ⟨(s_lower hδ hδM ha N hN).2,s_upper ha N hN⟩

/-- Math Workspace anchor: h-1312d87ed56e9a46
完整配对：常数噪声不可辨识与单方向余弦无噪声不可辨识；真实积分 M/(1+cosh(a_iN_i))≥M/2 exp(−a_iN_i)，任意算法的下界，取最慢方向与噪声合并。 -/
theorem s_ex3 {n:ℕ}{M δ:ℝ}{a:Fin (n+1)→ℝ}(hδ:0≤δ)(hδM:δ≤M)
    (ha:∀ i,0<a i)(N:Fin (n+1)→ℕ)(hN:∀ i,0<N i):
    (∀ A:SAlg N,ENNReal.ofReal δ≤sWorst M a δ N A) ∧
    (∀ i,uClass M a (sWitness M a N i) ∧
      (∀ j,sWitness M a N i (fun t=>(wGrid N j t:ℂ))=0) ∧
      vIntegral (sWitness M a N i)=(sAmp M (a i) (N i):ℂ) ∧
      M/2*Real.exp (-(a i*N i))≤sAmp M (a i) (N i) ∧
      (∀ A:SAlg N,ENNReal.ofReal (sAmp M (a i) (N i))≤sWorst M a δ N A)) ∧
    (∀ A:SAlg N,ENNReal.ofReal ((1/2:ℝ)*max δ (M*Real.exp (-rMin a N)))≤sWorst M a δ N A) ∧
    ENNReal.ofReal ((1/2:ℝ)*max δ (M*Real.exp (-rMin a N)))≤sMinimax M a δ N:=by
  refine ⟨(s_noise_lower hδ hδM a N).1,?_,(s_lower hδ hδM ha N hN).1,(s_lower hδ hδM ha N hN).2⟩
  intro i
  exact ⟨s_witness_class (hδ.trans hδM) ha N i,s_witness_zero_grid hN M a i,
    s_witness_integral hN M a i,s_amp_lower (hδ.trans hδM) (ha i) (N i),(s_dir_lower hδ hδM ha N hN i).1⟩

end
end MathLibrary.ApproximationTheory.TensorStripMinimax
