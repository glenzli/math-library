import MathLibrary.ApproximationTheory.TensorStripSeries
import MathLibrary.ApproximationTheory.PeriodicTrapezoid
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open MathLibrary.ApproximationTheory.TensorStripCoefficient
open MathLibrary.ApproximationTheory.TensorStripSeries
open Set MeasureTheory Function Filter
open scoped BigOperators Topology
noncomputable section

def zW (s:ℝ)(k:ℤ):ℝ:=(1+(k.natAbs:ℝ))^(-s)
def zMajor {d:ℕ}(s:ℝ)(k:Fin d→ℤ):ℝ:=∏ i,zW s (k i)
def zClass {d:ℕ}(M s:ℝ)(c:(Fin d→ℤ)→ℂ):Prop:=∀ k,‖c k‖≤M*zMajor s k
def zTerm {d:ℕ}(c:(Fin d→ℤ)→ℂ)(k:Fin d→ℤ)(x:Fin d→ℝ):ℂ:=c k*vBasis k x
def zFun {d:ℕ}(c:(Fin d→ℤ)→ℂ)(x:Fin d→ℝ):ℂ:=∑' k,zTerm c k x
def zI {d:ℕ}(f:(Fin d→ℝ)→ℂ):ℂ:=((1/(2*Real.pi)^d:ℝ):ℂ)*(∫ x in uBox d,f x)
def zCoeff {d:ℕ}(f:(Fin d→ℝ)→ℂ)(k:Fin d→ℤ):ℂ:=zI (fun x=>f x*vBasis (-k) x)

theorem z_weight_summable {s:ℝ}(hs:1<s):Summable (zW s):=by
  have H:Summable (fun n:ℕ=>1/|(n:ℝ)+1|^s):=(Real.summable_one_div_nat_add_rpow 1 s).mpr hs
  have h:∀ n:ℕ,zW s (n:ℤ)=1/|(n:ℝ)+1|^s:=by
    intro n
    rw [zW,Int.natAbs_natCast,abs_of_nonneg (by positivity),Real.rpow_neg (by positivity),one_div,add_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨H.congr (fun n=>(h n).symm),H.congr (fun n=>by rw [←h n];simp [zW])⟩

theorem z_weight_nonneg (s:ℝ)(k:ℤ):0≤zW s k:=by unfold zW;positivity

theorem z_product_summable {d:ℕ}(w:Fin d→ℤ→ℝ)(hS:∀ i,Summable (w i))(h0:∀ i k,0≤w i k):
    Summable (fun k:Fin d→ℤ=>∏ i,w i (k i)):=by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e:=Fin.consEquiv (fun _ :Fin (d+1)=>ℤ)
    let V:(Fin d→ℤ)→ℝ:=fun k=>∏ i,w i.succ (k i)
    have hV:Summable V:=ih (fun i=>w i.succ) (fun i=>hS i.succ) (fun i=>h0 i.succ)
    apply e.summable_iff.mp
    have he:∀ p:ℤ×(Fin d→ℤ),(∏ i,w i (e p i))=w 0 p.1*V p.2:=by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [Function.comp_def,he]
    exact (hS 0).mul_of_nonneg hV (h0 0) (fun k=>Finset.prod_nonneg fun i _=>h0 i.succ (k i))

theorem z_product_total {d:ℕ}(w:Fin d→ℤ→ℝ)(hS:∀ i,Summable (w i))(h0:∀ i k,0≤w i k):
    (∑' k:Fin d→ℤ,∏ i,w i (k i))=∏ i,∑' k:ℤ,w i k:=by
  induction d with
  | zero =>
    rw [tsum_eq_single (0:Fin 0→ℤ)]
    · simp
    · intro k hk;exact (hk (Subsingleton.elim _ _)).elim
  | succ d ih =>
    let e:=Fin.consEquiv (fun _ :Fin (d+1)=>ℤ)
    let V:(Fin d→ℤ)→ℝ:=fun k=>∏ i,w i.succ (k i)
    have hV:Summable V:=z_product_summable (fun i=>w i.succ) (fun i=>hS i.succ) (fun i=>h0 i.succ)
    have he:∀ p:ℤ×(Fin d→ℤ),(∏ i,w i (e p i))=w 0 p.1*V p.2:=by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    calc
      _=(∑' p:ℤ×(Fin d→ℤ),∏ i,w i (e p i)):=(e.tsum_eq _).symm
      _=(∑' j:ℤ,w 0 j)*(∑' k:Fin d→ℤ,V k):=by
        simp_rw [he]
        exact ((hS 0).tsum_mul_tsum hV ((hS 0).mul_of_nonneg hV (h0 0)
          (fun k=>Finset.prod_nonneg fun i _=>h0 i.succ (k i)))).symm
      _=_:=by
        unfold V
        rw [ih (fun i=>w i.succ) (fun i=>hS i.succ) (fun i=>h0 i.succ),Fin.prod_univ_succ]

theorem z_major_sum {d:ℕ}{s:ℝ}(hs:1<s):
    Summable (zMajor (d:=d) s) ∧ (∑' k:Fin d→ℤ,zMajor s k)=(∑' k:ℤ,zW s k)^d:=by
  refine ⟨z_product_summable (fun _=>zW s) (fun _=>z_weight_summable hs) (fun _=>z_weight_nonneg s),?_⟩
  unfold zMajor
  rw [z_product_total _ (fun _=>z_weight_summable hs) (fun _=>z_weight_nonneg s),Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem z_coeff_summable {d:ℕ}{M s:ℝ}(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    Summable (fun k=>‖c k‖):=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hc ((z_major_sum (d:=d) hs).1.mul_left M)

theorem z_basis_continuous {d:ℕ}(k:Fin d→ℤ):Continuous (vBasis k):=by
  unfold vBasis pExp
  fun_prop

theorem z_basis_zero {d:ℕ}(x:Fin d→ℝ):vBasis 0 x=1:=by simp [vBasis,pExp]

theorem z_basis_add {d:ℕ}(k l:Fin d→ℤ)(x:Fin d→ℝ):
    vBasis k x*vBasis l x=vBasis (k+l) x:=by
  unfold vBasis
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold pExp
  rw [←Complex.exp_add]
  congr 1
  simp only [Pi.add_apply,Int.cast_add]
  ring

theorem z_basis_periodic {d:ℕ}(k:Fin d→ℤ)(x:Fin d→ℝ)(j:Fin d):
    vBasis k (Function.update x j (x j+2*Real.pi))=vBasis k x:=by
  unfold vBasis
  apply Finset.prod_congr rfl
  intro i _
  by_cases h:i=j
  · subst i
    rw [Function.update_self,Complex.ofReal_add,p_exp_periodic]
  · rw [Function.update_of_ne h]

theorem z_fun_periodic {d:ℕ}(c:(Fin d→ℤ)→ℂ)(x:Fin d→ℝ)(j:Fin d):
    zFun c (Function.update x j (x j+2*Real.pi))=zFun c x:=by
  unfold zFun
  apply tsum_congr
  intro k
  rw [zTerm,zTerm,z_basis_periodic]

theorem z_term_norm {d:ℕ}(c:(Fin d→ℤ)→ℂ)(k:Fin d→ℤ)(x:Fin d→ℝ):
    ‖zTerm c k x‖=‖c k‖:=by rw [zTerm,norm_mul,v_basis_norm,mul_one]

theorem z_series {d:ℕ}{M s:ℝ}(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c)(x:Fin d→ℝ):
    HasSum (fun k=>zTerm c k x) (zFun c x):=by
  have H:=z_coeff_summable hs c hc
  have h:Summable (fun k=>‖zTerm c k x‖):=by simpa only [z_term_norm] using H
  exact h.of_norm.hasSum

theorem z_uniform {d:ℕ}{M s:ℝ}(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    HasSumUniformlyOn (zTerm c) (zFun c) univ ∧ Summable (fun k=>‖c k‖):=by
  have H:=z_coeff_summable hs c hc
  exact ⟨HasSumUniformlyOn.of_norm_le_summable H (fun k x _=>(z_term_norm c k x).le),H⟩

theorem z_I_const {d:ℕ}(c:ℂ):zI (fun _ :Fin d→ℝ=>c)=c:=by
  unfold zI
  rw [setIntegral_const,MeasureTheory.measureReal_def,(u_box_volume d).1]
  change ((1/(2*Real.pi)^d:ℝ):ℂ)*((((2*Real.pi)^d:ℝ):ℂ)*c)=c
  rw [←mul_assoc,←Complex.ofReal_mul,one_div,inv_mul_cancel₀ (pow_ne_zero _ Real.two_pi_pos.ne'),Complex.ofReal_one,one_mul]

theorem z_mode_box_zero {d:ℕ}{k:Fin d→ℤ}(hk:k≠0):zI (vBasis k)=0:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hk
  have hki:k i≠0:=hi
  have hI:(∫ x in Icc (0:ℝ) (2*Real.pi),pExp (k i) (x:ℂ))=0:=by
    have H:=q_mode_coeff_zero hki
    unfold qI at H
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,Measure.restrict_congr_set Ioc_ae_eq_Icc] at H
    exact smul_right_injective ℂ (show (1/(2*Real.pi):ℝ)≠0 by positivity) (by simpa only [smul_zero] using H)
  unfold zI vBasis uBox
  rw [←pi_univ_Icc,volume_pi,Measure.restrict_pi_pi]
  change (((1/(2*Real.pi)^d:ℝ):ℂ)*
    (∫ x:Fin d→ℝ,∏ j,pExp (k j) (x j:ℂ) ∂(Measure.pi (fun _ :Fin d=>volume.restrict (Icc 0 (2*Real.pi))))))=0
  have H:=integral_fintype_prod_eq_prod (fun j:Fin d=>fun x:ℝ=>pExp (k j) (x:ℂ))
    (μ:=fun _ :Fin d=>volume.restrict (Icc 0 (2*Real.pi)))
  calc
    _=((1/(2*Real.pi)^d:ℝ):ℂ)*(∏ j,∫ x in Icc (0:ℝ) (2*Real.pi),pExp (k j) (x:ℂ)):=
      congrArg (fun z:ℂ=>((1/(2*Real.pi)^d:ℝ):ℂ)*z) H
    _=0:=by rw [Finset.prod_eq_zero (Finset.mem_univ i) hI,mul_zero]

theorem z_mode_integral {d:ℕ}(k:Fin d→ℤ):zI (vBasis k)=if k=0 then 1 else 0:=by
  classical
  by_cases hk:k=0
  · rw [if_pos hk,hk]
    have he:vBasis (0:Fin d→ℤ)=(fun _=>1):=funext z_basis_zero
    rw [he,z_I_const]
  · rw [if_neg hk,z_mode_box_zero hk]

theorem z_I_mul {d:ℕ}(c:ℂ)(f:(Fin d→ℝ)→ℂ):zI (fun x=>c*f x)=c*zI f:=by
  unfold zI
  rw [show (∫ x in uBox d,c*f x)=c*∫ x in uBox d,f x from integral_const_mul c f]
  ring

theorem z_I_sum {d:ℕ}{ι:Type*}[Countable ι](F:ι→(Fin d→ℝ)→ℂ)(m:ι→ℝ)
    (hC:∀ j,Continuous (F j))(hm:∀ j x,‖F j x‖=m j)(hS:Summable m):
    zI (fun x=>∑' j,F j x)=∑' j,zI (F j):=by
  have hI:∀ j,Integrable (F j) (volume.restrict (uBox d)):=fun j=>
    (hC j).continuousOn.integrableOn_compact (by unfold uBox;exact isCompact_Icc)
  have hJ:Summable (fun j=>∫ x in uBox d,‖F j x‖):=by
    simp_rw [hm,setIntegral_const,MeasureTheory.measureReal_def,(u_box_volume d).1,smul_eq_mul]
    exact hS.mul_left _
  simp only [zI,←integral_tsum_of_summable_integral_norm hI hJ,tsum_mul_left]

theorem z_coeff_recover {d:ℕ}{M s:ℝ}(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c)(k:Fin d→ℤ):
    zCoeff (zFun c) k=c k:=by
  let F:(Fin d→ℤ)→(Fin d→ℝ)→ℂ:=fun l x=>c l*vBasis (l-k) x
  have hC:∀ l,Continuous (F l):=fun l=>continuous_const.mul (z_basis_continuous (l-k))
  have hm:∀ l x,‖F l x‖=‖c l‖:=by intro l x;unfold F;rw [norm_mul,v_basis_norm,mul_one]
  have he:∀ x,zFun c x*vBasis (-k) x=∑' l,F l x:=by
    intro x
    have hS:Summable (fun l=>zTerm c l x):=(z_series hs c hc x).summable
    rw [zFun, ←hS.tsum_mul_right]
    apply tsum_congr
    intro l
    unfold F
    rw [zTerm,mul_assoc,z_basis_add,sub_eq_add_neg]
  unfold zCoeff
  simp_rw [he,z_I_sum F _ hC hm (z_coeff_summable hs c hc)]
  rw [tsum_eq_single k]
  · unfold F
    rw [sub_self,z_I_mul,z_mode_integral,if_pos rfl,mul_one]
  · intro l hl
    unfold F
    rw [z_I_mul,z_mode_integral,if_neg (sub_ne_zero.mpr hl),mul_zero]

theorem z_integral {d:ℕ}{M s:ℝ}(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    zI (zFun c)=c 0:=by
  have H:=z_coeff_recover hs c hc (0:Fin d→ℤ)
  simpa [zCoeff,z_basis_zero] using H

theorem z_finite_sample {d:ℕ}{ι:Type*}[Fintype ι]{M s:ℝ}(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c)
    (x:ι→(Fin d→ℝ))(w:ι→ℂ):
    HasSum (fun k=>∑ j,w j*zTerm c k (x j)) (∑ j,w j*zFun c (x j)):=
  hasSum_sum (fun j _=>(z_series hs c hc (x j)).mul_left (w j))

/-- Math Workspace anchor: h-b52f90cde4a2e79b
真实多指标整数 Fourier 系数 c 与原乘积代数衰减 (1+|k_i|)^(−s)，s>1；逐维 p-series 和绝对可和及精确有限乘积总和，真实全实轴周期 Fourier 级数一致绝对收敛；真实盒 Lebesgue 积分逐项交换与 Fourier 系数逐个恢复，零频归一积分 I(f)=c0，并且任意有限线性采样可逐项。 -/
theorem z_mixed_series {d:ℕ}{M s:ℝ}(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    Summable (zMajor (d:=d) s) ∧
    (∑' k:Fin d→ℤ,zMajor s k)=(∑' k:ℤ,zW s k)^d ∧
    HasSumUniformlyOn (zTerm c) (zFun c) univ ∧
    Summable (fun k=>‖c k‖) ∧
    (∀ x j,zFun c (Function.update x j (x j+2*Real.pi))=zFun c x) ∧
    (∀ k,zCoeff (zFun c) k=c k) ∧ zI (zFun c)=c 0:=
  ⟨(z_major_sum hs).1,(z_major_sum hs).2,(z_uniform hs c hc).1,(z_uniform hs c hc).2,
    z_fun_periodic c,z_coeff_recover hs c hc,z_integral hs c hc⟩

end
end MathLibrary.ApproximationTheory.SmolyakMixedSeries
