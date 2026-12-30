import MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.StripDerivativeTail
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open Set Filter Metric
open scoped Topology BigOperators
noncomputable section

def tWeight (a:ℝ)(r n:ℕ):ℝ:=(n:ℝ)^r*Real.exp (-a*n)
def tMajor (M a:ℝ)(r:ℕ)(k:ℤ):ℝ:=M*tWeight a r k.natAbs
def tTerm (f:ℂ→ℂ)(r:ℕ)(k:ℤ)(x:ℝ):ℂ:=
  pCoeff f k*((k:ℂ)*Complex.I)^r*pExp k (x:ℂ)
def tC (a:ℝ)(r:ℕ):ℝ:=∑' j:ℕ,((1+j:ℕ):ℝ)^r*Real.exp (-a*j)
def tTail (a:ℝ)(r K:ℕ):ℝ:=∑' j:ℕ,tWeight a r (K+1+j)
def tSupError (f:ℂ→ℂ)(r K:ℕ):ℝ:=
  sSup (Set.range (fun x:ℝ=>‖iteratedDeriv r (fun y:ℝ=>f (y:ℂ)) x-
      iteratedDeriv r (fun y:ℝ=>pPoly f K (y:ℂ)) x‖))

theorem t_nat_summable {a:ℝ}(ha:0<a)(r:ℕ):Summable (tWeight a r):=
  Real.summable_pow_mul_exp_neg_nat_mul r ha

theorem t_major_summable {a:ℝ}(ha:0<a)(M:ℝ)(r:ℕ):Summable (tMajor M a r):=by
  rw [summable_int_iff_summable_nat_and_neg]
  have H:Summable (fun n:ℕ=>M*tWeight a r n):=(t_nat_summable ha r).mul_left M
  exact ⟨by simpa [tMajor] using H,by simpa [tMajor] using H⟩

theorem t_norm_bound {M a:ℝ}(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f)(r:ℕ)(k:ℤ)(x:ℝ):
    ‖tTerm f r k x‖≤tMajor M a r k:=by
  rw [tTerm,norm_mul,norm_mul,norm_pow,norm_mul,Complex.norm_intCast,p_abs_cast,Complex.norm_I,mul_one,
    p_exp_norm,Complex.ofReal_im,mul_zero,Real.exp_zero,mul_one]
  refine (mul_le_mul_of_nonneg_right (p_decay ha f hf k) (by positivity:0≤(k.natAbs:ℝ)^r)).trans_eq ?_
  unfold tMajor tWeight
  ring

theorem t_term_summable {M a:ℝ}(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f)(r:ℕ)(x:ℝ):
    Summable (fun k:ℤ=>‖tTerm f r k x‖):=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>t_norm_bound ha f hf r k x) (t_major_summable ha M r)

theorem t_term_deriv (f:ℂ→ℂ)(r:ℕ)(k:ℤ)(x:ℝ):
    HasDerivAt (tTerm f r k) (tTerm f (r+1) k x) x:=by
  have H:=(((Complex.ofRealCLM.hasDerivAt (x:=x)).const_mul ((k:ℂ)*Complex.I)).cexp).const_mul
    (pCoeff f k*((k:ℂ)*Complex.I)^r)
  convert H using 1
  simp only [tTerm,pExp,Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one,pow_succ]
  ring

theorem t_series_deriv {M a:ℝ}(hM:0≤M)(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f)(r:ℕ):
    iteratedDeriv r (fun x:ℝ=>f (x:ℂ))=fun x=>∑' k:ℤ,tTerm f r k x:=by
  induction r with
  | zero =>
    funext x
    have hh:(x:ℂ)∈pClosed 0:=by simp [pClosed]
    have H:=p_series hM ha le_rfl ha f hf (x:ℂ) hh
    simpa [iteratedDeriv_zero,tTerm,pTerm] using H.tsum_eq.symm
  | succ r ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    exact (hasDerivAt_tsum (t_major_summable ha M (r+1))
      (fun k y=>t_term_deriv f r k y) (fun k y=>t_norm_bound ha f hf (r+1) k y)
      (t_term_summable ha f hf r 0).of_norm x).deriv

theorem t_uniform_deriv {M a:ℝ}(hM:0≤M)(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f)(r:ℕ):
    HasSumUniformlyOn (fun k:ℤ=>tTerm f r k)
      (iteratedDeriv r (fun x:ℝ=>f (x:ℂ))) Set.univ:=by
  have H:=HasSumUniformlyOn.of_norm_le_summable (t_major_summable ha M r)
    (fun k x (_:x∈(Set.univ:Set ℝ))=>t_norm_bound ha f hf r k x)
  apply H.congr_right
  intro x _
  rw [t_series_deriv hM ha f hf r]

theorem t_poly_deriv (f:ℂ→ℂ)(K r:ℕ):
    iteratedDeriv r (fun x:ℝ=>pPoly f K (x:ℂ))=fun x=>∑ k∈pCut K,tTerm f r k x:=by
  induction r with
  | zero => funext x; simp [iteratedDeriv_zero,pPoly,pTerm,tTerm]
  | succ r ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    exact (HasDerivAt.fun_sum (u:=pCut K) (fun k _=>t_term_deriv f r k x)).deriv

theorem t_C_summable {a:ℝ}(ha:0<a)(r:ℕ):
    Summable (fun j:ℕ=>((1+j:ℕ):ℝ)^r*Real.exp (-a*j)):=by
  have hs:Summable (fun j:ℕ=>tWeight a r (1+j)):=(t_nat_summable ha r).comp_injective (add_right_injective 1)
  apply (hs.mul_left (Real.exp a)).congr
  intro j
  unfold tWeight
  push_cast
  rw [show -a*(1+(j:ℝ))=-a+ -a*j by ring,Real.exp_add]
  calc
    _=(Real.exp a*Real.exp (-a))*((1+(j:ℝ))^r*Real.exp (-a*j)):=by ring
    _=_:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

theorem t_C_nonneg (a:ℝ)(r:ℕ):0≤tC a r:=by
  unfold tC
  exact tsum_nonneg (fun _=>by positivity)

theorem t_tail_summable {a:ℝ}(ha:0<a)(r K:ℕ):
    Summable (fun j:ℕ=>tWeight a r (K+1+j)):=(t_nat_summable ha r).comp_injective (add_right_injective (K+1))

theorem t_shift_ineq (a:ℝ)(r K j:ℕ):
    tWeight a r (K+1+j)≤((K+1:ℕ):ℝ)^r*Real.exp (-a*(K+1:ℕ))*
      (((1+j:ℕ):ℝ)^r*Real.exp (-a*j)):=by
  have hN:K+1+j≤(K+1)*(1+j):=by nlinarith
  have hR:((K+1+j:ℕ):ℝ)^r≤(((K+1)*(1+j):ℕ):ℝ)^r:=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hN) _
  unfold tWeight
  rw [Nat.cast_add,show -a*(((K+1:ℕ):ℝ)+(j:ℝ))=-a*(K+1:ℕ)+ -a*j by ring,Real.exp_add]
  rw [Nat.cast_add] at hR
  refine (mul_le_mul_of_nonneg_right hR (by positivity : 0≤Real.exp (-a*(K+1:ℕ))*Real.exp (-a*j))).trans_eq ?_
  push_cast
  rw [mul_pow]
  ring

/-- Math Workspace anchor: h-1216f6f7b7c7b7ce
C_ar=Σ(1+j)^r exp(−aj) 有限，正负频率真尾恰为两倍正频移位；逐项 k=K+1+j 及多项式增长控制，得原截断上界。 -/
theorem t_tail_C {a:ℝ}(ha:0<a)(r K:ℕ):
    tTail a r K≤tC a r*((K+1:ℕ):ℝ)^r*Real.exp (-a*(K+1:ℕ)):=by
  unfold tTail tC
  have hS:Summable (fun j:ℕ=>((K+1:ℕ):ℝ)^r*Real.exp (-a*(K+1:ℕ))*
      (((1+j:ℕ):ℝ)^r*Real.exp (-a*j))):= (t_C_summable ha r).mul_left _
  refine ((t_tail_summable ha r K).tsum_le_tsum (t_shift_ineq a r K) hS).trans_eq ?_
  rw [tsum_mul_left]
  ring

theorem t_int_tail {a:ℝ}(ha:0<a)(M:ℝ)(r K:ℕ):
    (∑' k:ℤ,if K<k.natAbs then tMajor M a r k else 0)=2*M*tTail a r K:=by
  let F:ℤ→ℝ:=fun k=>if K<k.natAbs then tMajor M a r k else 0
  have hs:Summable F:=by
    refine (t_major_summable ha M r).norm.of_norm_bounded (f:=F) ?_
    intro k
    dsimp [F]
    split_ifs
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  have hEven:Function.Even F:=by intro k;simp [F,tMajor]
  change ∑' k:ℤ,F k=_
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hEven hs]
  have hzero:F 0=0:=by simp [F]
  rw [hzero,zero_add,two_nsmul]
  have hPN:(∑' n:ℕ+,F ((n:ℕ):ℤ))=∑' n:ℕ,F ((n+1:ℕ):ℤ):=tsum_pnat_eq_tsum_succ (f:=fun n:ℕ=>F (n:ℤ))
  rw [hPN]
  let G:ℕ→ℝ:=fun n=>F ((n+1:ℕ):ℤ)
  have hG:Summable G:=hs.comp_injective (by
    intro x y hh
    change ((x+1:ℕ):ℤ)=((y+1:ℕ):ℤ) at hh
    exact Nat.add_right_cancel (by exact_mod_cast hh : x+1=y+1))
  have hz:(∑ n∈Finset.range K,G n)=0:=by
    apply Finset.sum_eq_zero
    intro n hn
    have H:¬K<n+1:=by have :=Finset.mem_range.mp hn;omega
    simp only [G,F,Int.natAbs_natCast,if_neg H]
  change (∑' n:ℕ,G n)+(∑' n:ℕ,G n)=_
  rw [←hG.sum_add_tsum_nat_add K,hz,zero_add]
  have hGn:∀ n:ℕ,G (n+K)=M*tWeight a r (K+1+n):=by
    intro n
    simp only [G,F,Int.natAbs_natCast,if_pos (show K<n+K+1 by omega),tMajor]
    rw [show n+K+1=K+1+n by omega]
  simp_rw [hGn,tsum_mul_left,tTail]
  ring

theorem t_point_error {M a:ℝ}(hM:0≤M)(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f)(r K:ℕ)(x:ℝ):
    ‖iteratedDeriv r (fun y:ℝ=>f (y:ℂ)) x-
      iteratedDeriv r (fun y:ℝ=>pPoly f K (y:ℂ)) x‖≤2*M*tTail a r K:=by
  let u:ℤ→ℂ:=fun k=>tTerm f r k x
  have hB:=t_major_summable ha M r
  have hNorm:=t_term_summable ha f hf r x
  let S:Set ℤ:=(↑(pCut K):Set ℤ)ᶜ
  have hSN:Summable (fun k:S=>‖u k.val‖):=hNorm.subtype S
  have hSB:Summable (fun k:S=>tMajor M a r k.val):=hB.subtype S
  rw [t_series_deriv hM ha f hf r,t_poly_deriv,p_sum_cut u hNorm.of_norm K]
  change ‖∑' k:S,u k.val‖≤_
  calc
    _≤∑' k:S,‖u k.val‖:=norm_tsum_le_tsum_norm hSN
    _≤∑' k:S,tMajor M a r k.val:=hSN.tsum_le_tsum (fun k=>t_norm_bound ha f hf r k.val x) hSB
    _=(∑' k:ℤ,S.indicator (tMajor M a r) k):=tsum_subtype S (tMajor M a r)
    _=_:=by
      have he:∀ k:ℤ,S.indicator (tMajor M a r) k=(if K<k.natAbs then tMajor M a r k else 0):=by
        intro k
        rw [Set.indicator_apply]
        simp only [S,mem_compl_iff,Finset.mem_coe,p_cut_mem,not_le]
      simp_rw [he]
      exact t_int_tail ha M r K

/-- Math Workspace anchor: h-64302539b179e145
真实周期解析带函数的任意非负整数阶实轴 iteratedDeriv 与逐项 Fourier 导数级数相等，绝对且一致收敛；真截断 p_K 迭代导数有限和及误差上界。 -/
theorem t_sup_error {M a:ℝ}(hM:0≤M)(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f)(r K:ℕ):
    tSupError f r K≤2*M*tTail a r K ∧
    tSupError f r K≤2*tC a r*M*((K+1:ℕ):ℝ)^r*Real.exp (-a*(K+1:ℕ)):=by
  have H:tSupError f r K≤2*M*tTail a r K:=by
    unfold tSupError
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    exact t_point_error hM ha f hf r K x
  refine ⟨H,H.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (t_tail_C ha r K) (by positivity)).trans_eq (by ring)

end
end MathLibrary.ApproximationTheory.StripDerivativeTail
