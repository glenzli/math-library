import MathLibrary.ApproximationTheory.StripStableDifferentiation
import MathLibrary.ApproximationTheory.StripMinimaxNoise
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.StripDifferentiationMinimax
open MathLibrary.ApproximationTheory
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open MathLibrary.ApproximationTheory.StripMinimaxNoise
open MathLibrary.ApproximationTheory.StripDerivativeTail
open MathLibrary.ApproximationTheory.StripStableDifferentiation
open MathLibrary.ApproximationTheory.NikolskiiTrig
open scoped ENNReal ZMod
noncomputable section

abbrev mAlg (N:ℕ):= (ZMod N→ℂ)→(ℝ→ℂ)
abbrev mFullAlg := (ℝ→ℂ)→(ℝ→ℂ)
def mDeriv (r:ℕ)(f:ℂ→ℂ)(x:ℝ):ℂ:=iteratedDeriv r (fun t:ℝ=>f (t:ℂ)) x
def mNorm (r:ℕ)(f:ℂ→ℂ):ℝ≥0∞:=⨆ x:ℝ,ENNReal.ofReal ‖mDeriv r f x‖
def mError (r:ℕ)(g:ℝ→ℂ)(f:ℂ→ℂ):ℝ≥0∞:=⨆ x:ℝ,ENNReal.ofReal ‖g x-mDeriv r f x‖
def mWorst (M a δ:ℝ)(r N:ℕ)[NeZero N](A:mAlg N):ℝ≥0∞:=
  ⨆ f:{f:ℂ→ℂ // pClass M a f},⨆ η:{η:ZMod N→ℂ // ∀ j,‖η j‖≤δ},mError r (A (gObs f.val η.val)) f.val
def mMinimax (M a δ:ℝ)(r N:ℕ)[NeZero N]:ℝ≥0∞:=⨅ A:mAlg N,mWorst M a δ r N A
def mFullWorst (M a δ:ℝ)(r:ℕ)(A:mFullAlg):ℝ≥0∞:=
  ⨆ f:{f:ℂ→ℂ // pClass M a f},⨆ η:{η:ℝ→ℂ // ∀ x,‖η x‖≤δ},mError r (A (yFullObserve f.val η.val)) f.val
def mFullMinimax (M a δ:ℝ)(r:ℕ):ℝ≥0∞:=⨅ A:mFullAlg,mFullWorst M a δ r A
def mLowerK (M δ a:ℝ):ℕ:=max 1 (yK M δ a)
def mUpperK (M δ a:ℝ):ℕ:=max 1 ⌊yL M δ a⌋₊
def mRate (M δ a:ℝ)(r:ℕ):ℝ:=δ*(1+yL M δ a)^r
def mLow (M δ a:ℝ)(r:ℕ):ℝ:=Real.exp (-a)/(2:ℝ)^r*mRate M δ a r
def mHigh (M δ a:ℝ)(r:ℕ):ℝ:=gA a r*((2:ℝ)^r+1)*mRate M δ a r

theorem m_deriv_neg (r:ℕ)(f:ℂ→ℂ)(x:ℝ):mDeriv r (fun z=>-f z) x= -mDeriv r f x:=by
  simp [mDeriv]

theorem m_two_point (u v:ℂ):‖v‖≤max ‖u-v‖ ‖u+v‖:=by
  have H:=norm_sub_le (u+v) (u-v)
  rw [show u+v-(u-v)=2*v by ring,norm_mul,Complex.norm_two] at H
  linarith [le_max_left ‖u-v‖ ‖u+v‖,le_max_right ‖u-v‖ ‖u+v‖]

theorem m_two_error (r:ℕ)(f:ℂ→ℂ)(g:ℝ→ℂ):
    mNorm r f≤max (mError r g f) (mError r g (fun z=>-f z)):=by
  unfold mNorm
  apply iSup_le
  intro x
  rcases le_total ‖g x-mDeriv r f x‖ ‖g x+mDeriv r f x‖ with h|h
  · have H:= m_two_point (g x) (mDeriv r f x)
    rw [max_eq_right h] at H
    apply (ENNReal.ofReal_le_ofReal H).trans
    apply le_trans _ (le_max_right _ _)
    have Hx:=le_iSup (fun t:ℝ=>ENNReal.ofReal ‖g t-mDeriv r (fun z=>-f z) t‖) x
    rw [m_deriv_neg,sub_neg_eq_add] at Hx
    exact Hx
  · have H:=m_two_point (g x) (mDeriv r f x)
    rw [max_eq_left h] at H
    exact (ENNReal.ofReal_le_ofReal H).trans ((le_iSup (fun x:ℝ=>ENNReal.ofReal ‖g x-mDeriv r f x‖) x).trans (le_max_left _ _))

variable {N:ℕ} [NeZero N]

theorem m_worst_at {M a δ:ℝ}{r:ℕ}(A:mAlg N)(f:ℂ→ℂ)(hf:pClass M a f)
    (η:ZMod N→ℂ)(hη:∀ j,‖η j‖≤δ):
    mError r (A (gObs f η)) f≤mWorst M a δ r N A:=by
  unfold mWorst
  calc
    _≤⨆ e:{η:ZMod N→ℂ // ∀ j,‖η j‖≤δ},mError r (A (gObs f e.val)) f:=
      le_iSup (fun e:{η:ZMod N→ℂ // ∀ j,‖η j‖≤δ}=>mError r (A (gObs f e.val)) f) ⟨η,hη⟩
    _≤_:=le_iSup (fun v:{f:ℂ→ℂ // pClass M a f}=>⨆ e:{η:ZMod N→ℂ // ∀ j,‖η j‖≤δ},mError r (A (gObs v.val e.val)) v.val) ⟨f,hf⟩

theorem m_full_worst_at {M a δ:ℝ}{r:ℕ}(A:mFullAlg)(f:ℂ→ℂ)(hf:pClass M a f)
    (η:ℝ→ℂ)(hη:∀ x,‖η x‖≤δ):
    mError r (A (yFullObserve f η)) f≤mFullWorst M a δ r A:=by
  unfold mFullWorst
  calc
    _≤⨆ e:{η:ℝ→ℂ // ∀ x,‖η x‖≤δ},mError r (A (yFullObserve f e.val)) f:=
      le_iSup (fun e:{η:ℝ→ℂ // ∀ x,‖η x‖≤δ}=>mError r (A (yFullObserve f e.val)) f) ⟨η,hη⟩
    _≤_:=le_iSup (fun v:{f:ℂ→ℂ // pClass M a f}=>⨆ e:{η:ℝ→ℂ // ∀ x,‖η x‖≤δ},mError r (A (yFullObserve v.val e.val)) v.val) ⟨f,hf⟩

theorem m_ambiguity {M a δ:ℝ}{r:ℕ}(f:ℂ→ℂ)(hf:pClass M a f)
    (η η':ZMod N→ℂ)(hη:∀ j,‖η j‖≤δ)(hη':∀ j,‖η' j‖≤δ)
    (h:gObs f η=gObs (fun z=>-f z) η'):
    (∀ A:mAlg N,mNorm r f≤mWorst M a δ r N A) ∧ mNorm r f≤mMinimax M a δ r N:=by
  have H:∀ A:mAlg N,mNorm r f≤mWorst M a δ r N A:=by
    intro A
    refine (m_two_error r f (A (gObs f η))).trans (max_le ?_ ?_)
    · exact m_worst_at A f hf η hη
    · rw [h]
      exact m_worst_at A _ (y_neg_class f hf) η' hη'
  exact ⟨H,le_iInf H⟩

theorem m_full_ambiguity {M a δ:ℝ}{r:ℕ}(f:ℂ→ℂ)(hf:pClass M a f)
    (η η':ℝ→ℂ)(hη:∀ x,‖η x‖≤δ)(hη':∀ x,‖η' x‖≤δ)
    (h:yFullObserve f η=yFullObserve (fun z=>-f z) η'):
    mNorm r f≤mFullMinimax M a δ r:=by
  apply le_iInf
  intro A
  refine (m_two_error r f (A (yFullObserve f η))).trans (max_le ?_ ?_)
  · exact m_full_worst_at A f hf η hη
  · rw [h]
    exact m_full_worst_at A _ (y_neg_class f hf) η' hη'

theorem m_witness_deriv (M a:ℝ)(k r:ℕ)(x:ℝ):
    mDeriv r (qWitness M a k) x=((M*Real.exp (-a*k):ℝ):ℂ)*(Complex.I*(k:ℂ))^r*nMode (k:ℤ) x:=by
  induction r generalizing x with
  | zero =>
    unfold mDeriv qWitness nMode pExp
    simp only [iteratedDeriv_zero,pow_zero,mul_one,Int.cast_natCast]
    congr 2
    push_cast
    ring
  | succ r ih =>
    unfold mDeriv at *
    rw [iteratedDeriv_succ,funext ih]
    have H:HasDerivAt (fun y:ℝ=>((M*Real.exp (-a*k):ℝ):ℂ)*(Complex.I*(k:ℂ))^r*nMode (k:ℤ) y)
      (((M*Real.exp (-a*k):ℝ):ℂ)*(Complex.I*(k:ℂ))^r*(Complex.I*((k:ℤ):ℂ)*nMode (k:ℤ) x)) x:=
      (n_mode_deriv (k:ℤ) x).const_mul _
    rw [H.deriv,Int.cast_natCast,pow_succ]
    ring

theorem m_witness_norm {M a:ℝ}(hM:0≤M)(k r:ℕ)(x:ℝ):
    ‖mDeriv r (qWitness M a k) x‖=M*Real.exp (-a*k)*(k:ℝ)^r:=by
  rw [m_witness_deriv,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    norm_pow,norm_mul,Complex.norm_I,Complex.norm_natCast,one_mul,n_mode_norm,mul_one]

theorem m_witness_sup {M a:ℝ}(hM:0≤M)(k r:ℕ):
    mNorm r (qWitness M a k)=ENNReal.ofReal (M*Real.exp (-a*k)*(k:ℝ)^r):=by
  unfold mNorm
  simp_rw [m_witness_norm hM]
  simp

theorem m_log_identity {M δ a:ℝ}(hM:0<M)(hδ:0<δ)(ha:0<a):
    M*Real.exp (-a*yL M δ a)=δ:=by
  have h:a*yL M δ a=Real.log (M/δ):=by unfold yL;field_simp [ha.ne']
  rw [neg_mul,h,Real.exp_neg,Real.exp_log (div_pos hM hδ)]
  field_simp [hM.ne',hδ.ne']

theorem m_lower_k_bounds {M δ a:ℝ}(hδ:0<δ)(hδM:δ≤M)(ha:0<a):
    0<mLowerK M δ a ∧ yL M δ a≤(mLowerK M δ a:ℝ) ∧
    (mLowerK M δ a:ℝ)≤yL M δ a+1 ∧ (1+yL M δ a)/2≤(mLowerK M δ a:ℝ):=by
  obtain ⟨hL,hceil,hceil'⟩:=y_sizes hδ hδM ha
  have hm:1≤mLowerK M δ a:=le_max_left _ _
  have hmR:1≤(mLowerK M δ a:ℝ):=by exact_mod_cast hm
  have hc:(yK M δ a:ℝ)≤(mLowerK M δ a:ℝ):=by exact_mod_cast le_max_right 1 (yK M δ a)
  have hle:=hceil.trans hc
  refine ⟨by omega,hle,?_,by linarith⟩
  unfold mLowerK
  rcases le_total 1 (yK M δ a) with h|h
  · rw [max_eq_right h]
    exact hceil'.le
  · rw [max_eq_left h]
    norm_num
    linarith

theorem m_upper_k_bounds {M δ a:ℝ}(hδ:0<δ)(hδM:δ≤M)(ha:0<a):
    0<mUpperK M δ a ∧ yL M δ a<((mUpperK M δ a:ℕ):ℝ)+1 ∧
    (mUpperK M δ a:ℝ)≤1+yL M δ a ∧ ((mUpperK M δ a+1:ℕ):ℝ)≤2*(1+yL M δ a):=by
  have hL:0≤yL M δ a:=(y_sizes hδ hδM ha).1
  have hF:((⌊yL M δ a⌋₊:ℕ):ℝ)≤yL M δ a:=Nat.floor_le hL
  have hF':yL M δ a<((⌊yL M δ a⌋₊:ℕ):ℝ)+1:=Nat.lt_floor_add_one _
  have hM:1≤mUpperK M δ a:=le_max_left _ _
  have hK:((⌊yL M δ a⌋₊:ℕ):ℝ)≤(mUpperK M δ a:ℝ):=by exact_mod_cast le_max_right 1 ⌊yL M δ a⌋₊
  have hlt:yL M δ a<(mUpperK M δ a:ℝ)+1:=by linarith
  have hle:(mUpperK M δ a:ℝ)≤1+yL M δ a:=by
    unfold mUpperK
    rcases le_total 1 ⌊yL M δ a⌋₊ with h|h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      norm_num
      linarith
  exact ⟨by omega,hlt,hle,by push_cast;linarith⟩

theorem m_witness_rate_lower {M δ a:ℝ}(hM:0<M)(hδ:0<δ)(hδM:δ≤M)(ha:0<a)(r:ℕ):
    mLow M δ a r≤M*Real.exp (-a*(mLowerK M δ a:ℝ))*(mLowerK M δ a:ℝ)^r:=by
  let L:=yL M δ a
  let k:=mLowerK M δ a
  obtain ⟨_,_,hK,hKr⟩:=m_lower_k_bounds hδ hδM ha
  have Hexp:Real.exp (-a*(L+1))≤Real.exp (-a*(k:ℝ)):=Real.exp_le_exp.mpr (by
    exact mul_le_mul_of_nonpos_left hK (by linarith))
  have H:δ*Real.exp (-a)≤M*Real.exp (-a*(k:ℝ)):=by
    calc
      _=M*Real.exp (-a*(L+1)):=by rw [mul_add,mul_one,Real.exp_add,←mul_assoc,m_log_identity hM hδ ha]
      _≤_:=mul_le_mul_of_nonneg_left Hexp hM.le
  have hL:0≤L:=(y_sizes hδ hδM ha).1
  have hP:((1+L)/2)^r≤(k:ℝ)^r:=pow_le_pow_left₀ (by linarith) hKr _
  calc
    _=δ*Real.exp (-a)*((1+L)/2)^r:=by unfold mLow mRate L;rw [div_pow];ring
    _≤_:=mul_le_mul H hP (by positivity) (by positivity)

/-- Math Workspace anchor: h-4565c5bb36ee23a1
真实指数见证 f_k 与 −f_k 同为先验且可给零数据，实轴任意阶导数模恰 M exp(−ak)k^r；max(1,ceil L) 全部参数范围及明确常数；max(1,floor L) 上界匹配。 -/
theorem m_noise_minimax {M δ a:ℝ}(hM:0<M)(hδ:0<δ)(hδM:δ≤M)(ha:0<a)(r:ℕ):
    let k:=mLowerK M δ a
    ENNReal.ofReal (M*Real.exp (-a*k)*(k:ℝ)^r)≤mMinimax M a δ r N ∧
    ENNReal.ofReal (mLow M δ a r)≤mMinimax M a δ r N ∧
    ENNReal.ofReal (M*Real.exp (-a*k)*(k:ℝ)^r)≤mFullMinimax M a δ r ∧
    ENNReal.ofReal (mLow M δ a r)≤mFullMinimax M a δ r:=by
  dsimp only
  let k:=mLowerK M δ a
  let f:=qWitness M a k
  have hf:pClass M a f:=q_witness_class hM.le ha k
  have hr:∀ x:ℝ,‖f (x:ℂ)‖≤δ:=by
    intro x
    change ‖qWitness M a k (x:ℂ)‖≤δ
    rw [y_witness_real hM.le,←m_log_identity hM hδ ha]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (m_lower_k_bounds hδ hδM ha).2.1 (by linarith))) hM.le
  have hs:gObs f (fun j:ZMod N=>-f (sampleAngle j:ℂ))=
      gObs (fun z=>-f z) (fun j=>f (sampleAngle j:ℂ)):=by funext j;simp [gObs]
  obtain ⟨_,H⟩:=m_ambiguity (r:=r) f hf _ _ (fun j=>by simpa only [norm_neg] using hr (sampleAngle j)) (fun j=>hr (sampleAngle j)) hs
  have hs':yFullObserve f (fun x=>-f (x:ℂ))=yFullObserve (fun z=>-f z) (fun x=>f (x:ℂ)):=by
    funext x;simp [yFullObserve]
  have H':=m_full_ambiguity (r:=r) f hf _ _ (fun x=>by simpa only [norm_neg] using hr x) hr hs'
  have hh:mNorm r f=ENNReal.ofReal (M*Real.exp (-a*k)*(k:ℝ)^r):=m_witness_sup hM.le k r
  rw [hh] at H H'
  have hl:=ENNReal.ofReal_le_ofReal (m_witness_rate_lower hM hδ hδM ha r)
  exact ⟨H,hl.trans H,H',hl.trans H'⟩

theorem m_upper_algebra {M δ a:ℝ}(hM:0<M)(hδ:0<δ)(hδM:δ≤M)(ha:0<a)(r:ℕ):
    let K:=mUpperK M δ a
    gA a r*(M*((K+1:ℕ):ℝ)^r*Real.exp (-a*(K+1:ℕ))+δ*(K:ℝ)^r)≤mHigh M δ a r:=by
  dsimp only
  let K:=mUpperK M δ a
  let L:=yL M δ a
  have hL:0≤L:=(y_sizes hδ hδM ha).1
  obtain ⟨_,hlt,hle,hK⟩:=m_upper_k_bounds hδ hδM ha
  have hE:M*Real.exp (-a*(K+1:ℕ))≤δ:=by
    rw [←m_log_identity hM hδ ha]
    apply mul_le_mul_of_nonneg_left _ hM.le
    apply Real.exp_le_exp.mpr
    push_cast
    exact mul_le_mul_of_nonpos_left hlt.le (by linarith)
  have hP1:((K+1:ℕ):ℝ)^r≤(2*(1+L))^r:=pow_le_pow_left₀ (by positivity) hK _
  have hP2:(K:ℝ)^r≤(1+L)^r:=pow_le_pow_left₀ (by positivity) hle _
  have hA:0≤gA a r:=by unfold gA;have :=t_C_nonneg a 0;have :=t_C_nonneg a r;positivity
  have hT:M*((K+1:ℕ):ℝ)^r*Real.exp (-a*(K+1:ℕ))≤δ*(2*(1+L))^r:=by
    rw [show M*((K+1:ℕ):ℝ)^r*Real.exp (-a*(K+1:ℕ))=(M*Real.exp (-a*(K+1:ℕ)))*((K+1:ℕ):ℝ)^r by ring]
    exact mul_le_mul hE hP1 (by positivity) hδ.le
  have hN:δ*(K:ℝ)^r≤δ*(1+L)^r:=mul_le_mul_of_nonneg_left hP2 hδ.le
  refine (mul_le_mul_of_nonneg_left (add_le_add hT hN) hA).trans_eq ?_
  unfold mHigh mRate L
  rw [mul_pow]
  ring

theorem m_algorithm_upper {M δ a:ℝ}(hM:0<M)(hδ:0<δ)(hδM:δ≤M)(ha:0<a)(r:ℕ)
    (hN:3*mUpperK M δ a≤N):
    mWorst M a δ r N (gD (mUpperK M δ a) r)≤ENNReal.ofReal (mHigh M δ a r):=by
  unfold mWorst
  apply iSup_le
  intro f
  apply iSup_le
  intro η
  unfold mError
  apply iSup_le
  intro x
  exact ENNReal.ofReal_le_ofReal ((g_stable_error hM.le hδ.le ha f.val f.property _
    r (m_upper_k_bounds hδ hδM ha).1 hN η.val η.property x).trans (m_upper_algebra hM hδ hδM ha r))

/-- Math Workspace anchor: h-4282e50ac17f4f6a
实际任意实轴输出算法的 minimax 导数误差：噪声下界 e^(−a)·2^(−r)·δ(1+L)^r；充足采样 N≥3 max(1,⌊L⌋) 的显式上界 A_ar(2^r+1)δ(1+L)^r。对整实轴带噪数据同样成立下界；r=0 还原 δ。 -/
theorem m_joint_minimax {M δ a:ℝ}(hM:0<M)(hδ:0<δ)(hδM:δ≤M)(ha:0<a)(r:ℕ)
    (hN:3*mUpperK M δ a≤N):
    ENNReal.ofReal (mLow M δ a r)≤mMinimax M a δ r N ∧
    mMinimax M a δ r N≤ENNReal.ofReal (mHigh M δ a r):=by
  refine ⟨(m_noise_minimax (N:=N) hM hδ hδM ha r).2.1,?_⟩
  unfold mMinimax
  exact (iInf_le _ (gD (mUpperK M δ a) r)).trans (m_algorithm_upper hM hδ hδM ha r hN)

theorem m_zero_order (M δ a:ℝ):mRate M δ a 0=δ:=by simp [mRate]

end
end MathLibrary.ApproximationTheory.StripDifferentiationMinimax
