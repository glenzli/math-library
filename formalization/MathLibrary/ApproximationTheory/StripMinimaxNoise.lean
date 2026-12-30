import MathLibrary.ApproximationTheory.PeriodicTrapezoid
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.StripMinimaxNoise
open Set Filter Metric Complex
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open scoped Topology ENNReal
noncomputable section

def yRect (b:ℝ):Set ℂ:=Icc (0:ℝ) (2*Real.pi) ×ℂ Icc (-b) b
abbrev yOut (b:ℝ):=C(↑(yRect b),ℂ)
abbrev yAlg (N:ℕ)(b:ℝ):=(Fin N→ℂ)→yOut b
abbrev yFullAlg (b:ℝ):=(ℝ→ℂ)→yOut b
def yObserve (N:ℕ)(f:ℂ→ℂ)(η:Fin N→ℂ)(j:Fin N):ℂ:=f (qGrid N j.val:ℂ)+η j
def yFullObserve (f:ℂ→ℂ)(η:ℝ→ℂ)(x:ℝ):ℂ:=f (x:ℂ)+η x
def yNorm (f:ℂ→ℂ)(b:ℝ):ℝ≥0∞:=⨆ z:↑(yRect b),ENNReal.ofReal ‖f z.val‖
def yError {b:ℝ}(g:yOut b)(f:ℂ→ℂ):ℝ≥0∞:=⨆ z:↑(yRect b),ENNReal.ofReal ‖g z-f z.val‖
def yWorst (M a b δ:ℝ)(N:ℕ)(A:yAlg N b):ℝ≥0∞:=
  ⨆ f:{f:ℂ→ℂ // pClass M a f},⨆ η:{η:Fin N→ℂ // ∀ j,‖η j‖≤δ},
    yError (A (yObserve N f.val η.val)) f.val
def yMinimax (M a b δ:ℝ)(N:ℕ):ℝ≥0∞:=⨅ A:yAlg N b,yWorst M a b δ N A
def yFullWorst (M a b δ:ℝ)(A:yFullAlg b):ℝ≥0∞:=
  ⨆ f:{f:ℂ→ℂ // pClass M a f},⨆ η:{η:ℝ→ℂ // ∀ x,‖η x‖≤δ},
    yError (A (yFullObserve f.val η.val)) f.val
def yFullMinimax (M a b δ:ℝ):ℝ≥0∞:=⨅ A:yFullAlg b,yFullWorst M a b δ A
def yTheta (a b:ℝ):ℝ:=(a-b)/a
def yL (M δ a:ℝ):ℝ:=a⁻¹*Real.log (M/δ)
def yK (M δ a:ℝ):ℕ:=⌈yL M δ a⌉₊
def yRate (M δ a b:ℝ):ℝ:=M^(1-yTheta a b)*δ^(yTheta a b)
def yLower (M δ a b:ℝ):ℝ:=Real.exp (-(a-b))*yRate M δ a b

theorem y_rect_compact (b:ℝ):IsCompact (yRect b):=
  isCompact_Icc.reProdIm isCompact_Icc

theorem y_rect_zero {b:ℝ}(hb:0≤b):(0:ℂ)∈yRect b:=by
  simp [yRect,mem_reProdIm,Real.pi_pos.le,hb]

theorem y_rect_closed {b a:ℝ}(hba:b≤a):yRect b⊆pClosed a:=by
  intro z hz
  have H:= (mem_reProdIm.mp hz).2
  exact (abs_le.mpr H).trans hba

theorem y_theta {a b:ℝ}(hb:0<b)(hba:b<a):0<yTheta a b ∧ yTheta a b<1:=by
  have ha:0<a:=hb.trans hba
  unfold yTheta
  exact ⟨div_pos (sub_pos.mpr hba) ha,(div_lt_one ha).mpr (by linarith)⟩

theorem y_neg_class {M a:ℝ}(f:ℂ→ℂ)(hf:pClass M a f):
    pClass M a (fun z=>-f z):=
  ⟨hf.1.neg,hf.2.1.neg,fun z hz=>by change -f (z+(2*Real.pi:ℝ))= -f z;rw [hf.2.2.1 z hz],fun z hz=>by simpa only [norm_neg] using hf.2.2.2 z hz⟩

theorem y_norm_at (f:ℂ→ℂ)(b:ℝ)(z:↑(yRect b)):ENNReal.ofReal ‖f z.val‖≤yNorm f b:=by
  unfold yNorm
  exact le_iSup (fun w:↑(yRect b)=>ENNReal.ofReal ‖f w.val‖) z

theorem y_error_at {b:ℝ}(g:yOut b)(f:ℂ→ℂ)(z:↑(yRect b)):
    ENNReal.ofReal ‖g z-f z.val‖≤yError g f:=by
  unfold yError
  exact le_iSup (fun w:↑(yRect b)=>ENNReal.ofReal ‖g w-f w.val‖) z

theorem y_norm_attains {M a b:ℝ}(hb:0≤b)(hba:b≤a)(f:ℂ→ℂ)(hf:pClass M a f):
    ∃ z:↑(yRect b),yNorm f b=ENNReal.ofReal ‖f z.val‖:=by
  obtain ⟨z,hz,hmax⟩:=(y_rect_compact b).exists_isMaxOn ⟨0,y_rect_zero hb⟩
    ((hf.2.1.mono (y_rect_closed hba)).norm)
  refine ⟨⟨z,hz⟩,le_antisymm ?_ (y_norm_at f b ⟨z,hz⟩)⟩
  unfold yNorm
  exact iSup_le (fun w=>ENNReal.ofReal_le_ofReal (hmax w.property))

theorem y_worst_at {M a b δ:ℝ}{N:ℕ}(A:yAlg N b)(f:ℂ→ℂ)(hf:pClass M a f)
    (η:Fin N→ℂ)(hη:∀ j,‖η j‖≤δ):
    yError (A (yObserve N f η)) f≤yWorst M a b δ N A:=by
  unfold yWorst
  calc
    _≤⨆ e:{η:Fin N→ℂ // ∀ j,‖η j‖≤δ},yError (A (yObserve N f e.val)) f:=
      le_iSup (fun e:{η:Fin N→ℂ // ∀ j,‖η j‖≤δ}=>yError (A (yObserve N f e.val)) f) ⟨η,hη⟩
    _≤_:=le_iSup (fun v:{f:ℂ→ℂ // pClass M a f}=>⨆ e:{η:Fin N→ℂ // ∀ j,‖η j‖≤δ},yError (A (yObserve N v.val e.val)) v.val) ⟨f,hf⟩

theorem y_full_worst_at {M a b δ:ℝ}(A:yFullAlg b)(f:ℂ→ℂ)(hf:pClass M a f)
    (η:ℝ→ℂ)(hη:∀ x,‖η x‖≤δ):
    yError (A (yFullObserve f η)) f≤yFullWorst M a b δ A:=by
  unfold yFullWorst
  calc
    _≤⨆ e:{η:ℝ→ℂ // ∀ x,‖η x‖≤δ},yError (A (yFullObserve f e.val)) f:=
      le_iSup (fun e:{η:ℝ→ℂ // ∀ x,‖η x‖≤δ}=>yError (A (yFullObserve f e.val)) f) ⟨η,hη⟩
    _≤_:=le_iSup (fun v:{f:ℂ→ℂ // pClass M a f}=>⨆ e:{η:ℝ→ℂ // ∀ x,‖η x‖≤δ},yError (A (yFullObserve v.val e.val)) v.val) ⟨f,hf⟩

theorem y_two_sum {M a b:ℝ}(hb:0≤b)(hba:b≤a)(f:ℂ→ℂ)(hf:pClass M a f)(g:yOut b):
    2*yNorm f b≤yError g f+yError g (fun z=>-f z):=by
  obtain ⟨z,hz⟩:=y_norm_attains hb hba f hf
  have H:2*‖f z.val‖≤‖g z-f z.val‖+‖g z- -f z.val‖:=by
    have h:=norm_sub_le (g z- -f z.val) (g z-f z.val)
    rw [show g z- -f z.val-(g z-f z.val)=2*f z.val by ring,norm_mul] at h
    norm_num at h
    simpa only [sub_neg_eq_add,add_comm] using h
  rw [hz,two_mul,←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),←two_mul]
  calc
    _≤ENNReal.ofReal (‖g z-f z.val‖+‖g z- -f z.val‖):=ENNReal.ofReal_le_ofReal H
    _=ENNReal.ofReal ‖g z-f z.val‖+ENNReal.ofReal ‖g z- -f z.val‖:=ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _≤_:=add_le_add (y_error_at g f z) (y_error_at g (fun z=>-f z) z)

theorem y_two_max {M a b:ℝ}(hb:0≤b)(hba:b≤a)(f:ℂ→ℂ)(hf:pClass M a f)(g:yOut b):
    yNorm f b≤max (yError g f) (yError g (fun z=>-f z)):=by
  have H:=y_two_sum hb hba f hf g
  by_contra! h
  have h1:yError g f<yNorm f b:=(le_max_left _ _).trans_lt h
  have h2:yError g (fun z=>-f z)<yNorm f b:=(le_max_right _ _).trans_lt h
  have hh:=ENNReal.add_lt_add h1 h2
  rw [←two_mul] at hh
  exact (not_lt_of_ge H) hh

/-- Math Workspace anchor: h-2575acda51409243
真实 Fin N 样本和复有界噪声向量，任意算法输出目标闭矩形上的连续函数；E(A) 为所有实际先验/允许噪声/目标点的 supremum，E_* 为全算法 infimum。相同数据 ±f 的两误差和≥2‖f‖_b，从而任一算法与 minimax 下界 ‖f‖_b。 -/
theorem y_ambiguity {M a b δ:ℝ}{N:ℕ}(hb:0≤b)(hba:b≤a)(f:ℂ→ℂ)(hf:pClass M a f)
    (η η':Fin N→ℂ)(hη:∀ j,‖η j‖≤δ)(hη':∀ j,‖η' j‖≤δ)
    (h:yObserve N f η=yObserve N (fun z=>-f z) η'):
    (∀ A:yAlg N b,yNorm f b≤yWorst M a b δ N A) ∧ yNorm f b≤yMinimax M a b δ N:=by
  have H:∀ A:yAlg N b,yNorm f b≤yWorst M a b δ N A:=by
    intro A
    refine (y_two_max hb hba f hf (A (yObserve N f η))).trans (max_le ?_ ?_)
    · exact y_worst_at A f hf η hη
    · rw [h]
      exact y_worst_at A (fun z=>-f z) (y_neg_class f hf) η' hη'
  exact ⟨H,le_iInf H⟩

theorem y_full_ambiguity {M a b δ:ℝ}(hb:0≤b)(hba:b≤a)(f:ℂ→ℂ)(hf:pClass M a f)
    (η η':ℝ→ℂ)(hη:∀ x,‖η x‖≤δ)(hη':∀ x,‖η' x‖≤δ)
    (h:yFullObserve f η=yFullObserve (fun z=>-f z) η'):
    yNorm f b≤yFullMinimax M a b δ:=by
  unfold yFullMinimax
  apply le_iInf
  intro A
  refine (y_two_max hb hba f hf (A (yFullObserve f η))).trans (max_le ?_ ?_)
  · exact y_full_worst_at A f hf η hη
  · rw [h]
    exact y_full_worst_at A (fun z=>-f z) (y_neg_class f hf) η' hη'

theorem y_minimax_zero_bound {M a b δ:ℝ}(_hM:0≤M)(hba:b≤a)(N:ℕ):
    yMinimax M a b δ N≤ENNReal.ofReal M:=by
  unfold yMinimax
  refine (iInf_le _ (fun _=>(0:yOut b))).trans ?_
  unfold yWorst
  apply iSup_le
  intro f
  apply iSup_le
  intro η
  unfold yError
  apply iSup_le
  intro z
  have H:=f.property.2.2.2 z.val (y_rect_closed hba z.property)
  simpa using ENNReal.ofReal_le_ofReal H

theorem y_sizes {M δ a:ℝ}(hδ:0<δ)(hδM:δ≤M)(ha:0<a):
    0≤yL M δ a ∧ yL M δ a≤(yK M δ a:ℝ) ∧ (yK M δ a:ℝ)<yL M δ a+1:=by
  have hL:0≤yL M δ a:=mul_nonneg (inv_nonneg.mpr ha.le) (Real.log_nonneg ((one_le_div hδ).mpr hδM))
  exact ⟨hL,Nat.le_ceil _,Nat.ceil_lt_add_one hL⟩

theorem y_real_small {M δ a:ℝ}(hM:0<M)(hδ:0<δ)(hδM:δ≤M)(ha:0<a):
    M*Real.exp (-a*(yK M δ a:ℝ))≤δ:=by
  obtain ⟨_,hL,_⟩:=y_sizes hδ hδM ha
  have H:a*yL M δ a=Real.log (M/δ):=by unfold yL;field_simp
  have h:=mul_le_mul_of_nonneg_left hL ha.le
  rw [H] at h
  have he:Real.exp (-a*(yK M δ a:ℝ))≤δ/M:=by
    rw [←Real.exp_log (div_pos hδ hM),Real.log_div hδ.ne' hM.ne']
    apply Real.exp_le_exp.mpr
    rw [Real.log_div hM.ne' hδ.ne'] at h
    linarith
  exact (mul_le_mul_of_nonneg_left he hM.le).trans_eq (by field_simp)

theorem y_rate_identity {M δ a b:ℝ}(hM:0<M)(hδ:0<δ)(ha:0<a):
    yRate M δ a b=M*Real.exp (-(a-b)*yL M δ a):=by
  have hθ:(a-b)*yL M δ a=yTheta a b*Real.log (M/δ):=by
    unfold yL yTheta
    field_simp [ha.ne']
  rw [neg_mul,hθ]
  unfold yRate
  calc
    _=Real.exp (Real.log M*(1-yTheta a b)+Real.log δ*yTheta a b):=by
      rw [Real.rpow_def_of_pos hM,Real.rpow_def_of_pos hδ,←Real.exp_add]
    _=Real.exp (Real.log M)*Real.exp (-(yTheta a b*Real.log (M/δ))):=by
      rw [←Real.exp_add,Real.log_div hM.ne' hδ.ne']
      congr 1;ring
    _=_:=by rw [Real.exp_log hM]

theorem y_rate_eq {M δ a b:ℝ}(ha:0<a):
    yRate M δ a b=M^(b/a)*δ^(1-b/a):=by
  have hθ:yTheta a b=1-b/a:=by unfold yTheta;rw [sub_div,div_self ha.ne']
  rw [yRate,hθ,show (1:ℝ)-(1-b/a)=b/a by ring]

/-- Math Workspace anchor: h-9d6e29a444c885dc
复用真实两点不等式；对整数 ceil 选择真实指数见证，明确证明 k≥L、k<L+1，实轴模≤δ，M^(1−θ)δ^θ=M exp(−(a−b)L)=M^(b/a)δ^(1−b/a)，得到精确常数与全部数据不能改善。 -/
theorem y_rate_lower {M δ a b:ℝ}(hM:0<M)(hδ:0<δ)(hδM:δ≤M)(hb:0<b)(hba:b<a):
    yLower M δ a b≤M*Real.exp (-(a-b)*(yK M δ a:ℝ)):=by
  have ha:0<a:=hb.trans hba
  obtain ⟨_,_,hK⟩:=y_sizes hδ hδM ha
  have H:-(a-b)*(yL M δ a+1)≤-(a-b)*(yK M δ a:ℝ):=by
    nlinarith [mul_le_mul_of_nonneg_left hK.le (sub_nonneg.mpr hba.le)]
  rw [yLower,y_rate_identity hM hδ ha]
  calc
    _=M*Real.exp (-(a-b)*(yL M δ a+1)):=by
      rw [mul_add,mul_one,Real.exp_add]
      ring
    _≤_:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr H) hM.le

theorem y_witness_target {M a b:ℝ}(hM:0≤M)(hb:0≤b)(k:ℕ):
    yNorm (qWitness M a k) b=ENNReal.ofReal (M*Real.exp (-(a-b)*k)):=by
  have hB:∀ z:↑(yRect b),‖qWitness M a k z.val‖≤M*Real.exp (-(a-b)*k):=by
    intro z
    rw [q_witness_norm hM]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
    have hz: -b≤z.val.im:=(mem_reProdIm.mp z.property).2.1
    nlinarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k:0≤(k:ℝ))]
  apply le_antisymm
  · unfold yNorm
    exact iSup_le (fun z=>ENNReal.ofReal_le_ofReal (hB z))
  · have hz:(-((b:ℂ)*I))∈yRect b:=by simp [yRect,mem_reProdIm,hb,Real.pi_pos.le]
    have H:=y_norm_at (qWitness M a k) b ⟨-((b:ℂ)*I),hz⟩
    change ENNReal.ofReal ‖qWitness M a k (-((b:ℂ)*I))‖≤_ at H
    rw [q_witness_norm hM] at H
    simp only [neg_im,mul_I_im,ofReal_re] at H
    rwa [show -a*(k:ℝ)-k*(-b)=-(a-b)*k by ring] at H

theorem y_witness_real {M a:ℝ}(hM:0≤M)(k:ℕ)(x:ℝ):
    ‖qWitness M a k (x:ℂ)‖=M*Real.exp (-a*k):=by
  rw [q_witness_norm hM]
  simp

/-- Math Workspace anchor: h-8b2a875db1bb458c
对 0<δ≤M,0<b<a，实际 k=ceil(a⁻¹ log(M/δ))。真实 f_k 与 −f_k 的整实轴模≤δ，闭目标带范数 M e^{−(a−b)k}，所以有限样本与全部实轴带噪 minimax 都≥e^{−(a−b)}M^(1−θ)δ^θ。 -/
theorem y_noise_minimax {M δ a b:ℝ}(hM:0<M)(hδ:0<δ)(hδM:δ≤M)(hb:0<b)(hba:b<a)(N:ℕ):
    let k:=yK M δ a
    ENNReal.ofReal (M*Real.exp (-(a-b)*k))≤yMinimax M a b δ N ∧
    ENNReal.ofReal (yLower M δ a b)≤yMinimax M a b δ N ∧
    ENNReal.ofReal (M*Real.exp (-(a-b)*k))≤yFullMinimax M a b δ ∧
    ENNReal.ofReal (yLower M δ a b)≤yFullMinimax M a b δ:=by
  dsimp only
  let k:=yK M δ a
  let f:=qWitness M a k
  have ha:0<a:=hb.trans hba
  have hf:pClass M a f:=q_witness_class hM.le ha k
  have hr:∀ x:ℝ,‖f (x:ℂ)‖≤δ:=by
    intro x
    change ‖qWitness M a k (x:ℂ)‖≤δ
    rw [y_witness_real hM.le]
    exact y_real_small hM hδ hδM ha
  have hsame:yObserve N f (fun j=>-f (qGrid N j.val:ℂ))=
      yObserve N (fun z=>-f z) (fun j=>f (qGrid N j.val:ℂ)):=by
    funext j
    simp [yObserve]
  obtain ⟨_,hmin⟩:=y_ambiguity hb.le hba.le f hf _ _
    (fun j=>by simpa only [norm_neg] using hr (qGrid N j.val)) (fun j=>hr (qGrid N j.val)) hsame
  have hfullsame:yFullObserve f (fun x=>-f (x:ℂ))=
      yFullObserve (fun z=>-f z) (fun x=>f (x:ℂ)):=by
    funext x
    simp [yFullObserve]
  have hfull:=y_full_ambiguity hb.le hba.le f hf _ _
    (fun x=>by simpa only [norm_neg] using hr x) hr hfullsame
  have hh:=y_witness_target (a:=a) hM.le hb.le k
  change yNorm f b=ENNReal.ofReal (M*Real.exp (-(a-b)*k)) at hh
  rw [hh] at hmin hfull
  have hlow:=ENNReal.ofReal_le_ofReal (y_rate_lower hM hδ hδM hb hba)
  exact ⟨hmin,hlow.trans hmin,hfull,hlow.trans hfull⟩

end
end MathLibrary.ApproximationTheory.StripMinimaxNoise
