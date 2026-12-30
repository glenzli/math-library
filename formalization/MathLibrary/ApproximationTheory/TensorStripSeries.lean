import MathLibrary.ApproximationTheory.TensorStripCoefficient
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.TensorStripSeries
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.TensorStripCoefficient
open Set MeasureTheory Function Filter UnitAddTorus
open scoped BigOperators Topology Pointwise
noncomputable section

def vMod {d:ℕ}(x:Fin d→ℝ):UnitAddTorus (Fin d):=fun i=>(x i:UnitAddCircle)
def vRaw {d:ℕ}(f:(Fin d→ℂ)→ℂ)(x:Fin d→ℝ):ℂ:=f (fun i=>((2*Real.pi*x i:ℝ):ℂ))
def vRep {d:ℕ}(t:UnitAddTorus (Fin d)):Fin d→ℝ:=fun i=>Classical.choose (QuotientAddGroup.mk_surjective (t i))
def vFun {d:ℕ}(f:(Fin d→ℂ)→ℂ)(t:UnitAddTorus (Fin d)):ℂ:=vRaw f (vRep t)

theorem v_mod_rep {d:ℕ}(t:UnitAddTorus (Fin d)):vMod (vRep t)=t:=by
  funext i
  exact Classical.choose_spec (QuotientAddGroup.mk_surjective (t i))

theorem v_periodic {d:ℕ}{M:ℝ}{a:Fin d→ℝ}(ha:∀ i,0<a i)(f:(Fin d→ℂ)→ℂ)
    (hf:uClass M a f)(x:Fin d→ℝ)(i:Fin d):
    Periodic (fun t:ℝ=>vRaw f (Function.update x i t)) 1:=by
  intro t
  let z:Fin d→ℂ:=fun j=>((2*Real.pi*Function.update x i t j:ℝ):ℂ)
  have hz:z∈uClosed a:=by intro j;simpa [z] using (ha j).le
  have he:(fun j=>((2*Real.pi*Function.update x i (t+1) j:ℝ):ℂ))=
      Function.update z i (z i+(2*Real.pi:ℝ)):=by
    funext j
    by_cases h:j=i
    · subst j
      simp [z];ring
    · simp [z,Function.update_of_ne h]
  change f (fun j=>((2*Real.pi*Function.update x i (t+1) j:ℝ):ℂ))=f z
  rw [he]
  exact hf.2.2.1 z hz i

theorem v_update_integer {d:ℕ}{M:ℝ}{a:Fin d→ℝ}(ha:∀ i,0<a i)(f:(Fin d→ℂ)→ℂ)
    (hf:uClass M a f)(x:Fin d→ℝ)(i:Fin d)(m:ℤ):
    vRaw f (Function.update x i (x i+(m:ℝ)))=vRaw f x:=by
  have H:=(v_periodic ha f hf x i).int_mul m (x i)
  simpa using H

theorem v_fiber {d:ℕ}{M:ℝ}{a:Fin d→ℝ}(ha:∀ i,0<a i)(f:(Fin d→ℂ)→ℂ)
    (hf:uClass M a f)(x y:Fin d→ℝ)(h:vMod x=vMod y):vRaw f x=vRaw f y:=by
  classical
  have hZ:∀ i,∃ m:ℤ,x i=y i+(m:ℝ):=by
    intro i
    have hi:(x i:UnitAddCircle)=(y i:UnitAddCircle):=congrFun h i
    have h0:((x i-y i:ℝ):UnitAddCircle)=0:=by rw [AddCircle.coe_sub,hi,sub_self]
    obtain ⟨m,hm⟩:= (AddCircle.coe_eq_zero_iff (p:=(1:ℝ))).mp h0
    refine ⟨m,?_⟩
    rw [zsmul_eq_mul,mul_one] at hm
    linarith
  let z:Finset (Fin d)→Fin d→ℝ:=fun s i=>if i∈s then x i else y i
  have H:∀ s:Finset (Fin d),vRaw f (z s)=vRaw f y:=by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [z]
    | @insert i s hi ih =>
      obtain ⟨m,hm⟩:=hZ i
      have hz:z (insert i s)=Function.update (z s) i (z s i+(m:ℝ)):=by
        funext j
        by_cases hj:j=i
        · subst j
          simp [z,hi,hm]
        · simp [z,hj]
      rw [hz,v_update_integer ha f hf,ih]
  simpa [z] using H (Finset.univ:Finset (Fin d))

theorem v_fun_value {d:ℕ}{M:ℝ}{a:Fin d→ℝ}(ha:∀ i,0<a i)(f:(Fin d→ℂ)→ℂ)
    (hf:uClass M a f)(x:Fin d→ℝ):vFun f (vMod x)=vRaw f x:=
  v_fiber ha f hf _ _ (v_mod_rep _)

theorem v_raw_continuous {d:ℕ}{M:ℝ}{a:Fin d→ℝ}(ha:∀ i,0<a i)(f:(Fin d→ℂ)→ℂ)
    (hf:uClass M a f):Continuous (vRaw f):=by
  apply continuousOn_univ.mp
  refine hf.2.1.comp (show ContinuousOn (fun x:Fin d→ℝ=>fun i=>((2*Real.pi*x i:ℝ):ℂ)) univ by fun_prop) ?_
  intro x _ i
  simpa using (ha i).le

def vLift {d:ℕ}{M:ℝ}{a:Fin d→ℝ}(ha:∀ i,0<a i)(f:(Fin d→ℂ)→ℂ)(hf:uClass M a f):
    C(UnitAddTorus (Fin d),ℂ):=⟨vFun f,by
      have hq:IsOpenQuotientMap (vMod (d:=d)):=IsOpenQuotientMap.piMap (fun _=>QuotientAddGroup.isOpenQuotientMap_mk)
      apply hq.continuous_comp_iff.mp
      have H:(vFun f)∘vMod=vRaw f:=funext (v_fun_value ha f hf)
      rw [H]
      exact v_raw_continuous ha f hf⟩

theorem v_lift_value {d:ℕ}{M:ℝ}{a:Fin d→ℝ}(ha:∀ i,0<a i)(f:(Fin d→ℂ)→ℂ)
    (hf:uClass M a f)(x:Fin d→ℝ):vLift ha f hf (vMod x)=vRaw f x:=v_fun_value ha f hf x

def vBasis {d:ℕ}(k:Fin d→ℤ)(x:Fin d→ℝ):ℂ:=∏ i,pExp (k i) (x i:ℂ)
def vTerm {d:ℕ}(f:(Fin d→ℂ)→ℂ)(k:Fin d→ℤ)(x:Fin d→ℝ):ℂ:=uCoeff f k * vBasis k x
def vIntegral {d:ℕ}(f:(Fin d→ℂ)→ℂ):ℂ:=(1/(2*Real.pi)^d:ℝ) • ∫ x in uBox d,f (fun i=>(x i:ℂ))

theorem v_basis_eval {d:ℕ}(k:Fin d→ℤ)(x:Fin d→ℝ):
    mFourier k (vMod x)=vBasis k ((2*Real.pi:ℝ) • x):=by
  change (∏ i,fourier (k i) (x i:UnitAddCircle))=(∏ i,pExp (k i) (((2*Real.pi:ℝ) • x) i:ℂ))
  apply Finset.prod_congr rfl
  intro i _
  change fourier (k i) (x i:UnitAddCircle)=pExp (k i) ((2*Real.pi*x i:ℝ):ℂ)
  rw [fourier_coe_apply,pExp]
  congr 1
  push_cast
  ring

theorem v_box_scale (d:ℕ):
    (2*Real.pi:ℝ) • (Icc 0 1:Set (Fin d→ℝ))=uBox d:=by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ Real.two_pi_pos.ne']
  change (0≤(2*Real.pi)⁻¹ • x ∧ (2*Real.pi)⁻¹ • x≤1) ↔ x∈uBox d
  unfold uBox
  change (0≤(2*Real.pi)⁻¹ • x ∧ (2*Real.pi)⁻¹ • x≤1) ↔
    (0≤x ∧ x≤fun _=>2*Real.pi)
  simp only [Pi.le_def,Pi.zero_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,←div_eq_inv_mul]
  simp only [le_div_iff₀ Real.two_pi_pos,div_le_iff₀ Real.two_pi_pos,zero_mul,one_mul]

theorem v_fourier_coeff {d:ℕ}{M:ℝ}{a:Fin d→ℝ}(ha:∀ i,0<a i)(f:(Fin d→ℂ)→ℂ)
    (hf:uClass M a f)(k:Fin d→ℤ):mFourierCoeff (vLift ha f hf) k=uCoeff f k:=by
  let g:(Fin d→ℝ)→ℂ:=fun x=>f (fun i=>(x i:ℂ))*vBasis (-k) x
  have hS:({x:Fin d→ℝ | ∀ i,x i∈Ioc ((0:Fin d→ℝ) i) ((0:Fin d→ℝ) i+1)}:Set (Fin d→ℝ))
      =ᵐ[volume] (Icc 0 1:Set (Fin d→ℝ)):=by
    simpa [Set.pi] using (Measure.univ_pi_Ioc_ae_eq_Icc (μ:=fun _ :Fin d=> volume) (f:=0) (g:=1))
  rw [mFourierCoeff_eq_integral _ _ (0:Fin d→ℝ),Measure.restrict_congr_set hS]
  have he:∀ x:Fin d→ℝ,mFourier (-k) (vMod x) • vLift ha f hf (vMod x)=g ((2*Real.pi:ℝ) • x):=by
    intro x
    rw [v_basis_eval,v_lift_value,smul_eq_mul,mul_comm]
    rfl
  change (∫ x in (Icc 0 1:Set (Fin d→ℝ)),mFourier (-k) (vMod x) • vLift ha f hf (vMod x))=uCoeff f k
  simp_rw [he]
  rw [Measure.setIntegral_comp_smul_of_pos volume g (Icc 0 1) Real.two_pi_pos,v_box_scale]
  rw [Module.finrank_pi,Fintype.card_fin]
  unfold uCoeff uShift uWeighted
  rw [one_div]
  congr 1
  apply setIntegral_congr_fun isClosed_Icc.measurableSet
  intro x _
  have hz:uZ x 0=(fun i=>(x i:ℂ)):=by funext i;simp [uZ]
  simp [g,vBasis,uWeight,hz]

def vMajor {d:ℕ}(a:Fin d→ℝ)(k:Fin d→ℤ):ℝ:=∏ i,(Real.exp (-(a i)))^(k i).natAbs

theorem v_major_exp {d:ℕ}(a:Fin d→ℝ)(k:Fin d→ℤ):
    vMajor a k=Real.exp (-uExponent a k):=by
  unfold vMajor uExponent
  rw [←Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Real.exp_nat_mul]
  congr 1;ring

theorem v_geom_one {q:ℝ}(hq:0≤q)(hq1:q<1):
    (∑' k:ℤ,q^k.natAbs)=(1+q)/(1-q):=by
  have hS:Summable (fun k:ℤ=>q^k.natAbs):=by simpa using p_majorant_summable hq hq1 1
  have hEven:Function.Even (fun k:ℤ=>q^k.natAbs):=by intro k;simp
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hEven hS,two_nsmul]
  rw [tsum_pnat_eq_tsum_succ (f:=fun n:ℕ=>q^((n:ℤ).natAbs))]
  simp only [Int.natAbs_zero,pow_zero,Int.natAbs_natCast,pow_succ,tsum_mul_right,tsum_geometric_of_lt_one hq hq1]
  field_simp [show 1-q≠0 by linarith]
  ring

theorem v_major_summable {d:ℕ}(a:Fin d→ℝ)(ha:∀ i,0<a i):Summable (vMajor a):=by
  induction d with
  | zero =>
    exact Summable.of_finite
  | succ d ih =>
    let e:=Fin.consEquiv (fun _ :Fin (d+1)=>ℤ)
    let u:ℤ→ℝ:=fun k=>(Real.exp (-a 0))^k.natAbs
    let b:Fin d→ℝ:=fun i=>a i.succ
    have hU:Summable u:=by
      simpa [u] using p_majorant_summable (Real.exp_pos (-a 0)).le
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (ha 0))) 1
    have hV:Summable (vMajor b):=ih b (fun i=>ha i.succ)
    apply e.summable_iff.mp
    have hE:∀ p:ℤ×(Fin d→ℤ),vMajor a (e p)=u p.1*vMajor b p.2:=by
      intro p
      unfold vMajor
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [Function.comp_def,hE]
    exact hU.mul_of_nonneg hV (fun k=>by unfold u;positivity) (fun k=>by unfold vMajor;positivity)

theorem v_major_total {d:ℕ}(a:Fin d→ℝ)(ha:∀ i,0<a i):
    (∑' k:Fin d→ℤ,vMajor a k)=∏ i,(1+Real.exp (-a i))/(1-Real.exp (-a i)):=by
  induction d with
  | zero =>
    rw [tsum_eq_single (0:Fin 0→ℤ)]
    · simp [vMajor]
    · intro k hk
      exact (hk (Subsingleton.elim _ _)).elim
  | succ d ih =>
    let e:=Fin.consEquiv (fun _ :Fin (d+1)=>ℤ)
    let u:ℤ→ℝ:=fun k=>(Real.exp (-a 0))^k.natAbs
    let b:Fin d→ℝ:=fun i=>a i.succ
    have hU:Summable u:=by
      simpa [u] using p_majorant_summable (Real.exp_pos (-a 0)).le
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (ha 0))) 1
    have hV:=v_major_summable b (fun i=>ha i.succ)
    have hE:∀ p:ℤ×(Fin d→ℤ),vMajor a (e p)=u p.1*vMajor b p.2:=by
      intro p
      unfold vMajor
      rw [Fin.prod_univ_succ]
      rfl
    calc
      _=(∑' p:ℤ×(Fin d→ℤ),vMajor a (e p)):=(e.tsum_eq (vMajor a)).symm
      _=(∑' j:ℤ,u j)*(∑' k:Fin d→ℤ,vMajor b k):=by
        simp_rw [hE]
        exact (hU.tsum_mul_tsum hV (hU.mul_of_nonneg hV (fun k=>by unfold u;positivity)
          (fun k=>by unfold vMajor;positivity))).symm
      _=_:=by
        rw [show (∑' j:ℤ,u j)=(1+Real.exp (-a 0))/(1-Real.exp (-a 0)) from
          v_geom_one (Real.exp_pos (-a 0)).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (ha 0))),
          ih b (fun i=>ha i.succ),Fin.prod_univ_succ]

theorem v_coeff_norm_summable {n:ℕ}{M:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i)
    (f:(Fin (n+1)→ℂ)→ℂ)(hf:uClass M a f):Summable (fun k=>‖uCoeff f k‖):=by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ ((v_major_summable a ha).mul_left M)
  intro k
  rw [v_major_exp]
  exact u_coeff_decay ha f hf k

theorem v_basis_norm {d:ℕ}(k:Fin d→ℤ)(x:Fin d→ℝ):‖vBasis k x‖=1:=by
  unfold vBasis
  rw [norm_prod]
  simp [p_exp_norm]

theorem v_term_norm {d:ℕ}(f:(Fin d→ℂ)→ℂ)(k:Fin d→ℤ)(x:Fin d→ℝ):
    ‖vTerm f k x‖=‖uCoeff f k‖:=by rw [vTerm,norm_mul,v_basis_norm,mul_one]

theorem v_series {n:ℕ}{M:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i)
    (f:(Fin (n+1)→ℂ)→ℂ)(hf:uClass M a f)(x:Fin (n+1)→ℝ):
    HasSum (fun k=>vTerm f k x) (f (fun i=>(x i:ℂ))):=by
  have hS:Summable (mFourierCoeff (vLift ha f hf)):=by
    apply (v_coeff_norm_summable ha f hf).of_norm.congr
    intro k
    exact (v_fourier_coeff ha f hf k).symm
  let y:Fin (n+1)→ℝ:=fun i=>x i/(2*Real.pi)
  have hy:(2*Real.pi:ℝ) • y=x:=by
    funext i
    change 2*Real.pi*(x i/(2*Real.pi))=x i
    field_simp
  have H:=hasSum_mFourier_series_apply_of_summable hS (vMod y)
  simpa only [v_fourier_coeff ha f hf,v_basis_eval,hy,v_lift_value,vRaw,
    smul_eq_mul,vTerm,show (fun i=>((2*Real.pi*y i:ℝ):ℂ))=(fun i=>(x i:ℂ)) by
      funext i;exact congrArg Complex.ofReal (congrFun hy i)] using H

theorem v_zero_coeff {d:ℕ}(f:(Fin d→ℂ)→ℂ):vIntegral f=uCoeff f 0:=by
  rw [vIntegral,u_coeff_real_formula]
  simp

/-- Math Workspace anchor: h-ac90515d92fd17f0
真实多维闭管周期函数降至连续单位实环面；盒尺度变换严格对齐原积分系数；指数主控的精确有限乘积可和，Fourier 级数在全实轴一致绝对收敛且等于原函数，归一化积分为零频系数。 -/
theorem v_uniform_absolute {n:ℕ}{M:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i)
    (f:(Fin (n+1)→ℂ)→ℂ)(hf:uClass M a f):
    HasSumUniformlyOn (vTerm f) (fun x=>f (fun i=>(x i:ℂ))) univ ∧
    Summable (fun k=>‖uCoeff f k‖) ∧ vIntegral f=uCoeff f 0:=by
  have hS:=v_coeff_norm_summable ha f hf
  have H:=HasSumUniformlyOn.of_norm_le_summable hS
    (fun k x (_:x∈(univ:Set (Fin (n+1)→ℝ)))=>le_of_eq (v_term_norm f k x))
  refine ⟨H.congr_right (fun x _=>(v_series ha f hf x).tsum_eq),hS,v_zero_coeff f⟩

/-- Math Workspace anchor: h-95e60d79fc1a97d8
完整复用原多维盒 Fubini 位移与系数指数衰减，主控精确总和为有限几何乘积，且原真实 Fourier 级数一致绝对收敛于 f。 -/
theorem v_ex1 {n:ℕ}{M:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i)
    (f:(Fin (n+1)→ℂ)→ℂ)(hf:uClass M a f):
    (∀ k,‖uCoeff f k‖≤M*Real.exp (-uExponent a k)) ∧
    (∀ k y,(∀ i,|y i|<a i)→uCoeff f k=(1/(2*Real.pi)^(n+1):ℝ) • uShift (uWeighted f k) y) ∧
    (∑' k:Fin (n+1)→ℤ,M*Real.exp (-uExponent a k)) =
      M*∏ i,(1+Real.exp (-a i))/(1-Real.exp (-a i)) ∧
    HasSumUniformlyOn (vTerm f) (fun x=>f (fun i=>(x i:ℂ))) univ ∧
    Summable (fun k=>‖uCoeff f k‖):=by
  refine ⟨u_coeff_decay ha f hf,?_,?_,(v_uniform_absolute ha f hf).1,(v_uniform_absolute ha f hf).2.1⟩
  · intro k y hy
    exact u_coeff_shift ha f hf k y hy
  · simp_rw [←v_major_exp]
    rw [tsum_mul_left,v_major_total a ha]

end
end MathLibrary.ApproximationTheory.TensorStripSeries
