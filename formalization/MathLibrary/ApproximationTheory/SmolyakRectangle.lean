import MathLibrary.ApproximationTheory.SmolyakTensorDifference
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Order.Filter.AtTopBot.Finset

namespace MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.TensorStripSeries
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open Set Function Filter
open scoped BigOperators Classical Topology
noncomputable section

def nRect (d R:ℕ):Finset (Fin d→ℕ):=Fintype.piFinset (fun _=>Finset.range (R+1))
def nQW (l:ℕ)(x:ℝ):ℂ:=if x∈xGrid l then mQWeight l else 0
def nDW : ℕ→ℝ→ℂ
  | 0,x=>nQW 0 x
  | l+1,x=>nQW (l+1) x-nQW l x
def nTensorQ {d:ℕ}(R:ℕ)(f:(Fin d→ℝ)→ℂ):ℂ:=
  ∑ x∈mGrid (fun _=>R),(∏ _ :Fin d,mQWeight R)*f x
def nResponse {d:ℕ}(R:ℕ)(k:Fin d→ℤ):ℂ:=∏ i,xQ R (xMode (k i))

theorem n_grid_mono : Monotone xGrid :=
  monotone_nat_of_le_succ x_grid_nested

theorem n_rect_mem {d R:ℕ}(l:Fin d→ℕ):l∈nRect d R↔∀ i,l i≤R:=by
  unfold nRect
  simp only [Fintype.mem_piFinset,Finset.mem_range,Nat.lt_succ_iff]

theorem n_rect_monotone (d:ℕ):Monotone (nRect d):=by
  intro a b hab l hl
  exact (n_rect_mem l).mpr (fun i=>((n_rect_mem l).mp hl i).trans hab)

theorem n_rect_eventually (d:ℕ):Tendsto (nRect d) atTop atTop:=by
  apply (n_rect_monotone d).tendsto_atTop_finset
  intro l
  refine ⟨mLevel l,(n_rect_mem l).mpr ?_⟩
  intro i
  unfold mLevel
  exact Finset.single_le_sum (fun j _=>Nat.zero_le (l j)) (Finset.mem_univ i)

theorem n_weight_inside {l:ℕ}{x:ℝ}(hx:x∈xGrid l):nDW l x=mWeight l x:=by
  cases l with
  | zero=>simp only [nDW,nQW,if_pos hx,mWeight]
  | succ l=>simp only [nDW,nQW,if_pos hx,mWeight]

theorem n_weight_outside {l:ℕ}{x:ℝ}(hx:x∉xGrid l):nDW l x=0:=by
  cases l with
  | zero=>simp only [nDW,nQW,if_neg hx]
  | succ l=>
    have h':x∉xGrid l:=fun h=>hx (x_grid_nested l h)
    simp only [nDW,nQW,if_neg hx,if_neg h',sub_self]

theorem n_weights_telescope (R:ℕ)(x:ℝ):
    (∑ l∈Finset.range (R+1),nDW l x)=nQW R x:=by
  induction R with
  | zero=>simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,nDW]
  | succ R ih=>
    rw [Finset.sum_range_succ,ih,nDW]
    ring

theorem nD_expand {d R:ℕ}(l:Fin d→ℕ)(hl:∀ i,l i≤R)(f:(Fin d→ℝ)→ℂ):
    mD l f=∑ x∈mGrid (fun _=>R),(∏ i,nDW (l i) (x i))*f x:=by
  classical
  have hSub:mGrid l⊆mGrid (fun _=>R):=Fintype.piFinset_subset _ _ (fun i=>n_grid_mono (hl i))
  unfold mD
  calc
    _=(∑ x∈mGrid l,(∏ i,nDW (l i) (x i))*f x):=by
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      exact (n_weight_inside (Fintype.mem_piFinset.mp hx i)).symm
    _=_:=Finset.sum_subset hSub (by
      intro x _ hx
      have H:¬∀ i,x i∈xGrid (l i):=fun h=>hx (Fintype.mem_piFinset.mpr h)
      push Not at H
      obtain ⟨i,hi⟩:=H
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (n_weight_outside hi),zero_mul])

theorem n_rectangle_identity {d:ℕ}(R:ℕ)(f:(Fin d→ℝ)→ℂ):
    (∑ l∈nRect d R,mD l f)=nTensorQ R f:=by
  classical
  calc
    _=(∑ l∈nRect d R,∑ x∈mGrid (fun _=>R),(∏ i,nDW (l i) (x i))*f x):=by
      apply Finset.sum_congr rfl
      intro l hl
      exact nD_expand l ((n_rect_mem l).mp hl) f
    _=(∑ x∈mGrid (fun _=>R),∑ l∈nRect d R,(∏ i,nDW (l i) (x i))*f x):=Finset.sum_comm
    _=_:=by
      unfold nTensorQ
      apply Finset.sum_congr rfl
      intro x hx
      rw [←Finset.sum_mul,nRect,←Finset.prod_univ_sum (fun _ :Fin d=>Finset.range (R+1)) (fun i l=>nDW l (x i))]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [n_weights_telescope,nQW,if_pos (Fintype.mem_piFinset.mp hx i)]

theorem nQ_basis {d:ℕ}(R:ℕ)(k:Fin d→ℤ):nTensorQ R (vBasis k)=nResponse R k:=by
  unfold nTensorQ mGrid vBasis nResponse
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Finset.prod_univ_sum (fun _=>xGrid R) (fun i x=>mQWeight R*pExp (k i) (x:ℂ))]
  apply Finset.prod_congr rfl
  intro i _
  unfold mQWeight
  rw [x_grid_sum,Finset.mul_sum]
  rfl

theorem nQ_mul {d:ℕ}(R:ℕ)(a:ℂ)(f:(Fin d→ℝ)→ℂ):
    nTensorQ R (fun x=>a*f x)=a*nTensorQ R f:=by
  unfold nTensorQ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem nQ_term {d:ℕ}(R:ℕ)(c:(Fin d→ℤ)→ℂ)(k:Fin d→ℤ):
    nTensorQ R (zTerm c k)=c k*nResponse R k:=by
  unfold zTerm
  rw [nQ_mul,nQ_basis]

theorem nQ_series {d:ℕ}{M s:ℝ}(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c)(R:ℕ):
    HasSum (fun k=>c k*nResponse R k) (nTensorQ R (zFun c)):=by
  have H:HasSum (fun k=>∑ x∈mGrid (fun _=>R),(∏ _ :Fin d,mQWeight R)*zTerm c k x)
      (∑ x∈mGrid (fun _=>R),(∏ _ :Fin d,mQWeight R)*zFun c x):=
    hasSum_sum (fun x _=>(z_series hs c hc x).mul_left _)
  change HasSum (fun k=>nTensorQ R (zTerm c k)) (nTensorQ R (zFun c)) at H
  simpa only [nQ_term] using H

theorem n_response_zero {d:ℕ}(R:ℕ):nResponse R (0:Fin d→ℤ)=1:=by
  unfold nResponse
  simp only [Pi.zero_apply,x_orth,dvd_zero,if_true,Finset.prod_const_one]

theorem n_response_eventual_zero {d:ℕ}{k:Fin d→ℤ}(hk:k≠0):
    ∀ᶠ R:ℕ in atTop,nResponse R k=0:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hk
  have hki:k i≠0:=hi
  filter_upwards [eventually_ge_atTop (xV (k i)+1)] with R hR
  have hq:xQ R (xMode (k i))=0:=by
    rw [x_orth,if_neg (fun hd=>by have h: R≤xV (k i):=(x_dvd_valuation hki R).mp hd;omega)]
  unfold nResponse
  exact Finset.prod_eq_zero (Finset.mem_univ i) hq

theorem n_response_norm {d:ℕ}(R:ℕ)(k:Fin d→ℤ):‖nResponse R k‖≤1:=by
  unfold nResponse
  rw [norm_prod]
  exact Finset.prod_le_one (fun i _=>norm_nonneg _) (fun i _=>by rw [x_orth];split_ifs <;> simp)

theorem nResponse_limit {d:ℕ}(k:Fin d→ℤ):
    Tendsto (fun R:ℕ=>nResponse R k) atTop (𝓝 (if k=0 then 1 else 0)):=by
  by_cases hk:k=0
  · subst k
    rw [if_pos rfl]
    simpa only [n_response_zero] using
      (tendsto_const_nhds : Tendsto (fun _:ℕ=>(1:ℂ)) atTop (𝓝 1))
  · rw [if_neg hk]
    refine tendsto_const_nhds.congr' ?_
    exact (n_response_eventual_zero hk).mono fun R hr=>hr.symm

theorem nQ_limit {d:ℕ}{M s:ℝ}(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    Tendsto (fun R:ℕ=>nTensorQ R (zFun c)) atTop (𝓝 (zI (zFun c))) :=by
  have H:=tendsto_tsum_of_dominated_convergence
    (f:=fun R:ℕ=>fun k:Fin d→ℤ=>c k*nResponse R k)
    (g:=fun k:Fin d→ℤ=>c k*(if k=0 then 1 else 0))
    (z_coeff_summable hs c hc)
    (fun k=>tendsto_const_nhds.mul (nResponse_limit k))
    (Eventually.of_forall fun R k=>by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (n_response_norm R k) (norm_nonneg _)).trans_eq (mul_one _))
  have hSum:(∑' k:Fin d→ℤ,c k*(if k=0 then 1 else 0))=c 0:=by
    rw [tsum_eq_single 0]
    · simp
    · intro k hk;rw [if_neg hk,mul_zero]
  rw [hSum] at H
  have he:(fun R:ℕ=>∑' k:Fin d→ℤ,c k*nResponse R k)=
      (fun R:ℕ=>nTensorQ R (zFun c)):=funext (fun R=>(nQ_series hs c hc R).tsum_eq)
  rw [he] at H
  rw [z_integral hs c hc]
  exact H

theorem nD_integral_sum {d:ℕ}{M s:ℝ}(hM:0≤M)(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    HasSum (fun l:Fin d→ℕ=>mD l (zFun c)) (zI (zFun c)):=by
  have H:Summable (fun l:Fin d→ℕ=>mD l (zFun c)):=(mD_absolute_summable hM hs c hc).of_norm
  have hrect:=H.hasSum.comp (n_rect_eventually d)
  change Tendsto (fun R:ℕ=>∑ l∈nRect d R,mD l (zFun c)) atTop
    (𝓝 (∑' l:Fin d→ℕ,mD l (zFun c))) at hrect
  simp_rw [n_rectangle_identity] at hrect
  have he:=tendsto_nhds_unique hrect (nQ_limit hs c hc)
  rw [←he]
  exact H.hasSum

/-- Math Workspace anchor: h-52a8c599f768d3e2
张量矩形所有差值对任意实际函数精确望远镜为直接矩形梯形网格采样；非零多频模式最终消失、零频始终为一，mixed Fourier 绝对可和系数主控逐项取极限；真实归一盒积分等于全部张量差值绝对可和总和。 -/
theorem n_rectangle_and_integral {d:ℕ}{M s:ℝ}(hM:0≤M)(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    (∀ R:ℕ,∀ f:(Fin d→ℝ)→ℂ,(∑ l∈nRect d R,mD l f)=nTensorQ R f) ∧
    (∀ k:Fin d→ℤ,Tendsto (fun R:ℕ=>nResponse R k) atTop (𝓝 (if k=0 then 1 else 0))) ∧
    Tendsto (fun R:ℕ=>nTensorQ R (zFun c)) atTop (𝓝 (zI (zFun c))) ∧
    Summable (fun l:Fin d→ℕ=>‖mD l (zFun c)‖) ∧
    HasSum (fun l:Fin d→ℕ=>mD l (zFun c)) (zI (zFun c)) ∧
    zI (zFun c)=∑' l:Fin d→ℕ,mD l (zFun c):=
  ⟨n_rectangle_identity,nResponse_limit,nQ_limit hs c hc,mD_absolute_summable hM hs c hc,
    nD_integral_sum hM hs c hc,(nD_integral_sum hM hs c hc).tsum_eq.symm⟩

end
end MathLibrary.ApproximationTheory.SmolyakRectangle
