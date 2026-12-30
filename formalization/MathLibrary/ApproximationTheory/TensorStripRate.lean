import MathLibrary.ApproximationTheory.TensorStripTrapezoid
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.TensorStripRate
open MathLibrary.ApproximationTheory.TensorStripCoefficient
open MathLibrary.ApproximationTheory.TensorStripSeries
open MathLibrary.ApproximationTheory.TensorStripTrapezoid
open Set Filter Function
open scoped BigOperators
noncomputable section

def rQ {n:ℕ}(a:Fin (n+1)→ℝ)(N:Fin (n+1)→ℕ):ℝ:=
  Finset.univ.sup' Finset.univ_nonempty (fun i=>Real.exp (-wScale a N i))
def rQ0 {n:ℕ}(a:Fin (n+1)→ℝ):ℝ:=
  Finset.univ.sup' Finset.univ_nonempty (fun i=>Real.exp (-a i))
def rMin {n:ℕ}(a:Fin (n+1)→ℝ)(N:Fin (n+1)→ℕ):ℝ:=
  Finset.univ.inf' Finset.univ_nonempty (wScale a N)
def rC (d:ℕ)(q0:ℝ):ℝ:=
  ∑ k∈Finset.Icc 1 d,(d.choose k:ℝ)*(2/(1-q0))^k*q0^(k-1)

theorem r_q0_lt_one {n:ℕ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i):0<rQ0 a ∧ rQ0 a<1:=by
  obtain ⟨i,_,hi⟩:=Finset.exists_mem_eq_sup' (s:=(Finset.univ:Finset (Fin (n+1))))
    Finset.univ_nonempty (fun i=>Real.exp (-a i))
  change rQ0 a=Real.exp (-a i) at hi
  rw [hi]
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos (ha i))⟩

theorem r_q_bounds {n:ℕ}{a:Fin (n+1)→ℝ}{N:Fin (n+1)→ℕ}(ha:∀ i,0<a i)(hN:∀ i,0<N i):
    (∀ i,0<Real.exp (-wScale a N i) ∧ Real.exp (-wScale a N i)≤rQ a N) ∧
    0<rQ a N ∧ rQ a N≤rQ0 a:=by
  have h1:∀ i,Real.exp (-wScale a N i)≤rQ a N:=by
    intro i
    exact Finset.le_sup' (fun j:Fin (n+1)=>Real.exp (-wScale a N j)) (Finset.mem_univ i)
  refine ⟨fun i=>⟨Real.exp_pos _,h1 i⟩,(Real.exp_pos _).trans_le (h1 0),?_⟩
  unfold rQ
  apply Finset.sup'_le
  intro i _
  have hi:1≤(N i:ℝ):=by exact_mod_cast hN i
  have H:a i≤wScale a N i:=by unfold wScale;nlinarith [mul_le_mul_of_nonneg_left hi (ha i).le]
  exact (Real.exp_le_exp.mpr (neg_le_neg H)).trans (Finset.le_sup' (fun j:Fin (n+1)=>Real.exp (-a j)) (Finset.mem_univ i))

theorem r_q_min {n:ℕ}(a:Fin (n+1)→ℝ)(N:Fin (n+1)→ℕ):rQ a N=Real.exp (-rMin a N):=by
  obtain ⟨i,_,hi⟩:=Finset.exists_mem_eq_inf' (s:=(Finset.univ:Finset (Fin (n+1)))) Finset.univ_nonempty (wScale a N)
  change rMin a N=wScale a N i at hi
  apply le_antisymm
  · unfold rQ
    apply Finset.sup'_le
    intro j _
    exact Real.exp_le_exp.mpr (neg_le_neg (Finset.inf'_le (wScale a N) (Finset.mem_univ j)))
  · rw [hi]
    exact Finset.le_sup' (fun j:Fin (n+1)=>Real.exp (-wScale a N j)) (Finset.mem_univ i)

theorem r_factor {x q q0:ℝ}(hx:0≤x)(hxq:x≤q)(hqq:q≤q0)(hq0:q0<1):
    (1+x)/(1-x)≤1+2*q/(1-q0):=by
  have hx1:0<1-x:=by linarith
  have h01:0<1-q0:=by linarith
  rw [show (1+x)/(1-x)=1+2*x/(1-x) by field_simp;ring]
  apply add_le_add_right
  have hq:0≤q:=hx.trans hxq
  calc
    2*x/(1-x)≤2*q/(1-x):=div_le_div_of_nonneg_right (by linarith) hx1.le
    _≤2*q/(1-q0):=div_le_div_of_nonneg_left (by positivity) h01 (by linarith)

theorem r_binomial (d:ℕ)(q q0:ℝ)(hq:0≤q)(hqq:q≤q0)(hq0:q0<1):
    (1+(2/(1-q0))*q)^d-1≤rC d q0*q:=by
  classical
  let t:=2/(1-q0)
  have ht:0≤t:=by unfold t; exact div_nonneg (by norm_num) (by linarith)
  have hI:Finset.Icc 1 d=(Finset.range (d+1)).erase 0:=by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_erase,Finset.mem_range]
    omega
  have H:=add_pow (t*q) (1:ℝ) d
  rw [add_comm (t*q) 1] at H
  simp only [one_pow,mul_one] at H
  rw [←Finset.sum_erase_add _ _ (by simp:0∈Finset.range (d+1)),←hI] at H
  simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] at H
  have hsum:(1+t*q)^d-1=∑ k∈Finset.Icc 1 d,(t*q)^k*(d.choose k:ℝ):=by linarith
  change (1+t*q)^d-1≤rC d q0*q
  unfold rC
  rw [hsum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  have hk1:1≤k:=(Finset.mem_Icc.mp hk).1
  have hpow:q^(k-1)≤q0^(k-1):=pow_le_pow_left₀ hq hqq _
  have he:(t*q)^k*(d.choose k:ℝ)=(d.choose k:ℝ)*t^k*q^(k-1)*q:=by
    have hqk:q^k=q^(k-1)*q:=by
      rw [←pow_succ,show k-1+1=k by omega]
    rw [mul_pow,hqk]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hq

theorem r_product_bound {d:ℕ}(x:Fin d→ℝ)(q q0:ℝ)(hx:∀ i,0≤x i)(hxq:∀ i,x i≤q)
    (hq:0≤q)(hqq:q≤q0)(hq0:q0<1):
    (∏ i,(1+x i)/(1-x i))-1≤rC d q0*q:=by
  have hprod:(∏ i,(1+x i)/(1-x i))≤(∏ _:Fin d,(1+(2/(1-q0))*q)):=by
    apply Finset.prod_le_prod
    · intro i _
      have hi:x i<1:=(hxq i).trans_lt (hqq.trans_lt hq0)
      exact div_nonneg (by linarith [hx i]) (by linarith)
    · intro i _
      have H:=r_factor (hx i) (hxq i) hqq hq0
      rwa [show 2*q/(1-q0)=(2/(1-q0))*q by ring] at H
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hprod
  exact (sub_le_sub_right hprod 1).trans (r_binomial d q q0 hq hqq hq0)

theorem r_actual_product {n:ℕ}{a:Fin (n+1)→ℝ}{N:Fin (n+1)→ℕ}(ha:∀ i,0<a i)(hN:∀ i,0<N i):
    (∏ i,(1+Real.exp (-wScale a N i))/(1-Real.exp (-wScale a N i)))-1≤rC (n+1) (rQ0 a)*rQ a N:=by
  obtain ⟨hi,hq,hqq⟩:=r_q_bounds ha hN
  exact r_product_bound (fun i=>Real.exp (-wScale a N i)) _ _
    (fun i=>(hi i).1.le) (fun i=>(hi i).2) hq.le hqq (r_q0_lt_one ha).2

/-- Math Workspace anchor: h-1912b4bd1c44b319
正维真实各向 q_i、最大 q、固定带宽最大 q0 及最小 a_iN_i；精确证 0<q≤q0<1、q=e^{-min_i a_iN_i}，逐因子界与真实有限二项展开给原显式 C，再推真实带噪张量梯形误差 δ+C M exp(−min_i a_iN_i)。 -/
theorem r_noisy_rate {n:ℕ}{M:ℝ}{a:Fin (n+1)→ℝ}(ha:∀ i,0<a i)
    (f:(Fin (n+1)→ℂ)→ℂ)(hf:uClass M a f)(N:Fin (n+1)→ℕ)(hN:∀ i,0<N i)
    (δ:ℝ)(e:WGridIndex N→ℂ)(he:∀ j,‖e j‖≤δ):
    ‖wMean N (fun j=>f (fun i=>(wGrid N j i:ℂ))+e j)-vIntegral f‖≤
      δ+rC (n+1) (rQ0 a)*M*Real.exp (-rMin a N):=by
  have hM:0≤M:=(norm_nonneg _).trans (hf.2.2.2 0 (by intro i;simpa using (ha i).le))
  have Hb:=mul_le_mul_of_nonneg_left (r_actual_product ha hN) hM
  rw [r_q_min] at Hb
  have HC:wBound M a N≤rC (n+1) (rQ0 a)*M*Real.exp (-rMin a N):=by
    unfold wBound
    simpa only [mul_left_comm M,←mul_assoc] using Hb
  exact (w_noisy_error ha f hf N hN δ e he).trans (by linarith only [HC])

end
end MathLibrary.ApproximationTheory.TensorStripRate
