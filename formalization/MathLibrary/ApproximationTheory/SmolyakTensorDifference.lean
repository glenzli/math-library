import MathLibrary.ApproximationTheory.SmolyakLayerBound
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.TensorStripSeries
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakLayerBound
open Set Function Filter
open scoped BigOperators Classical Topology
noncomputable section

def mQWeight (l:ℕ):ℂ:=((2^l:ℕ):ℂ)⁻¹
def mWeight : ℕ→ℝ→ℂ
  | 0,_=>mQWeight 0
  | l+1,x=>mQWeight (l+1)-(if x∈xGrid l then mQWeight l else 0)
def mGrid {d:ℕ}(l:Fin d→ℕ):Finset (Fin d→ℝ):=Fintype.piFinset (fun i=>xGrid (l i))
def mLevel {d:ℕ}(l:Fin d→ℕ):ℕ:=∑ i,l i
def mD {d:ℕ}(l:Fin d→ℕ)(f:(Fin d→ℝ)→ℂ):ℂ:=∑ x∈mGrid l,(∏ i,mWeight (l i) (x i))*f x
def mResponse {d:ℕ}(l:Fin d→ℕ)(k:Fin d→ℤ):ℂ:=∏ i,xDelta (l i) (xMode (k i))
def mDecay (s:ℝ)(l:ℕ):ℝ:=(2:ℝ)^(-s*(l:ℝ))

theorem m_weight_sum (l:ℕ)(g:ℝ→ℂ):
    (∑ x∈xGrid l,mWeight l x*g x)=xDelta l g:=by
  classical
  cases l with
  | zero =>
    rw [xDelta,x_grid_sum]
    simp only [mWeight,mQWeight,Finset.mul_sum]
  | succ l =>
    rw [xDelta,x_grid_sum,x_grid_sum]
    simp only [mWeight,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,mQWeight]
    congr 1
    have H:(∑ x∈xGrid (l+1),(if x∈xGrid l then ((2^l:ℕ):ℂ)⁻¹ else 0)*g x)=
        ∑ x∈xGrid l,((2^l:ℕ):ℂ)⁻¹*g x:=by
      simp_rw [ite_mul,zero_mul]
      rw [←Finset.sum_filter]
      have hh:(xGrid (l+1)).filter (fun x=>x∈xGrid l)=xGrid l:=by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun h=>h.2,fun h=>⟨x_grid_nested l h,h⟩⟩
      rw [hh]
    rw [H,←Finset.mul_sum]

theorem mD_basis {d:ℕ}(l:Fin d→ℕ)(k:Fin d→ℤ):mD l (vBasis k)=mResponse l k:=by
  unfold mD mGrid vBasis mResponse
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Finset.prod_univ_sum (fun i=>xGrid (l i)) (fun i x=>mWeight (l i) x*pExp (k i) (x:ℂ))]
  apply Finset.prod_congr rfl
  intro i _
  exact m_weight_sum (l i) (xMode (k i))

theorem mD_mul {d:ℕ}(l:Fin d→ℕ)(a:ℂ)(f:(Fin d→ℝ)→ℂ):mD l (fun x=>a*f x)=a*mD l f:=by
  unfold mD
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem mD_term {d:ℕ}(l:Fin d→ℕ)(c:(Fin d→ℤ)→ℂ)(k:Fin d→ℤ):
    mD l (zTerm c k)=c k*mResponse l k:=by
  unfold zTerm
  rw [mD_mul,mD_basis]

theorem mD_series {d:ℕ}{M s:ℝ}(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c)(l:Fin d→ℕ):
    HasSum (fun k=>c k*mResponse l k) (mD l (zFun c)):=by
  have H:HasSum (fun k=>∑ x∈mGrid l,(∏ i,mWeight (l i) (x i))*zTerm c k x)
      (∑ x∈mGrid l,(∏ i,mWeight (l i) (x i))*zFun c x):=
    hasSum_sum (fun x _=>(z_series hs c hc x).mul_left _)
  change HasSum (fun k=>mD l (zTerm c k)) (mD l (zFun c)) at H
  simpa only [mD_term] using H

theorem m_response_norm {d:ℕ}(l:Fin d→ℕ)(k:Fin d→ℤ):
    ‖mResponse l k‖=∏ i,‖xDelta (l i) (xMode (k i))‖:=by unfold mResponse;rw [norm_prod]

theorem m_term_bound {d:ℕ}{M s:ℝ}(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c)(l:Fin d→ℕ)(k:Fin d→ℤ):
    ‖c k*mResponse l k‖≤M*(∏ i,yLayer s (l i) (k i)):=by
  rw [norm_mul,m_response_norm]
  refine (mul_le_mul_of_nonneg_right (hc k) (Finset.prod_nonneg fun _ _=>norm_nonneg _)).trans_eq ?_
  unfold zMajor yLayer
  rw [Finset.prod_mul_distrib,mul_assoc]

theorem mD_product_bound {d:ℕ}{M s:ℝ}(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c)(l:Fin d→ℕ):
    ‖mD l (zFun c)‖≤M*∏ i,yB s (l i):=by
  have hS:Summable (fun k:Fin d→ℤ=>M*∏ i,yLayer s (l i) (k i)):=
    (z_product_summable (fun i=>yLayer s (l i)) (fun i=>y_layer_summable hs (l i))
      (fun i=>y_layer_nonneg s (l i))).mul_left M
  have hN:Summable (fun k=>‖c k*mResponse l k‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (m_term_bound c hc l) hS
  rw [←(mD_series hs c hc l).tsum_eq]
  calc
    _≤∑' k:Fin d→ℤ,‖c k*mResponse l k‖:=norm_tsum_le_tsum_norm hN
    _≤∑' k:Fin d→ℤ,M*∏ i,yLayer s (l i) (k i):=hN.tsum_le_tsum (m_term_bound c hc l) hS
    _=_:=by
      rw [tsum_mul_left,z_product_total _ (fun i=>y_layer_summable hs (l i))
        (fun i=>y_layer_nonneg s (l i))]
      rfl

theorem m_C_nonneg (s:ℝ):0≤yC s:=by
  unfold yC
  exact (show 0≤1+2*yZeta s by linarith [y_zeta_nonneg s]).trans (le_max_left _ _)

theorem m_decay_product {d:ℕ}(s:ℝ)(l:Fin d→ℕ):
    (∏ i,mDecay s (l i))=mDecay s (mLevel l):=by
  unfold mDecay mLevel
  rw [←Real.rpow_sum_of_pos (by norm_num:0<(2:ℝ)),Nat.cast_sum,Finset.mul_sum]

theorem mD_exp_bound {d:ℕ}{M s:ℝ}(hM:0≤M)(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c)(l:Fin d→ℕ):
    ‖mD l (zFun c)‖≤M*(yC s)^d*mDecay s (mLevel l):=by
  have H:(∏ i,yB s (l i))≤∏ i,yC s*mDecay s (l i):=
    Finset.prod_le_prod (fun i _=>y_B_nonneg s (l i)) (fun i _=>y_uniform_layer hs (l i))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,m_decay_product] at H
  exact (mD_product_bound hs c hc l).trans
    ((mul_le_mul_of_nonneg_left H hM).trans_eq (mul_assoc _ _ _).symm)

theorem m_decay_nonneg (s:ℝ)(l:ℕ):0≤mDecay s l:=by unfold mDecay;positivity

theorem m_decay_summable {s:ℝ}(hs:1<s):Summable (mDecay s):=by
  have hq:(2:ℝ)^(-s)<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have H:=summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) (-s)) hq
  apply H.congr
  intro l
  rw [mDecay,Real.rpow_mul (by norm_num:0≤(2:ℝ)),Real.rpow_natCast]

theorem m_nat_prod_summable {d:ℕ}(w:Fin d→ℕ→ℝ)(hS:∀ i,Summable (w i))(h0:∀ i k,0≤w i k):
    Summable (fun k:Fin d→ℕ=>∏ i,w i (k i)):=by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e:=Fin.consEquiv (fun _ :Fin (d+1)=>ℕ)
    let V:(Fin d→ℕ)→ℝ:=fun k=>∏ i,w i.succ (k i)
    have hV:Summable V:=ih (fun i=>w i.succ) (fun i=>hS i.succ) (fun i=>h0 i.succ)
    apply e.summable_iff.mp
    have he:∀ p:ℕ×(Fin d→ℕ),(∏ i,w i (e p i))=w 0 p.1*V p.2:=by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [Function.comp_def,he]
    exact (hS 0).mul_of_nonneg hV (h0 0) (fun k=>Finset.prod_nonneg fun i _=>h0 i.succ (k i))

theorem m_nat_prod_total {d:ℕ}(w:Fin d→ℕ→ℝ)(hS:∀ i,Summable (w i))(h0:∀ i k,0≤w i k):
    (∑' k:Fin d→ℕ,∏ i,w i (k i))=∏ i,∑' k:ℕ,w i k:=by
  induction d with
  | zero =>
    rw [tsum_eq_single (0:Fin 0→ℕ)]
    · simp
    · intro k hk;exact (hk (Subsingleton.elim _ _)).elim
  | succ d ih =>
    let e:=Fin.consEquiv (fun _ :Fin (d+1)=>ℕ)
    let V:(Fin d→ℕ)→ℝ:=fun k=>∏ i,w i.succ (k i)
    have hV:Summable V:=m_nat_prod_summable (fun i=>w i.succ) (fun i=>hS i.succ) (fun i=>h0 i.succ)
    have he:∀ p:ℕ×(Fin d→ℕ),(∏ i,w i (e p i))=w 0 p.1*V p.2:=by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    calc
      _=(∑' p:ℕ×(Fin d→ℕ),∏ i,w i (e p i)):=(e.tsum_eq _).symm
      _=(∑' j:ℕ,w 0 j)*(∑' k:Fin d→ℕ,V k):=by
        simp_rw [he]
        exact ((hS 0).tsum_mul_tsum hV ((hS 0).mul_of_nonneg hV (h0 0)
          (fun k=>Finset.prod_nonneg fun i _=>h0 i.succ (k i)))).symm
      _=_:=by
        unfold V
        rw [ih (fun i=>w i.succ) (fun i=>hS i.succ) (fun i=>h0 i.succ),Fin.prod_univ_succ]

theorem m_decay_level_total {d:ℕ}{s:ℝ}(hs:1<s):
    (∑' l:Fin d→ℕ,mDecay s (mLevel l))=(∑' l:ℕ,mDecay s l)^d:=by
  rw [←show (fun l:Fin d→ℕ=>∏ i,mDecay s (l i))=(fun l=>mDecay s (mLevel l)) from funext (m_decay_product s)]
  rw [m_nat_prod_total _ (fun _=>m_decay_summable hs) (fun _=>m_decay_nonneg s),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem m_decay_level_summable {d:ℕ}{s:ℝ}(hs:1<s):Summable (fun l:Fin d→ℕ=>mDecay s (mLevel l)):=by
  have H:=m_nat_prod_summable (d:=d) (fun _=>mDecay s) (fun _=>m_decay_summable hs) (fun _=>m_decay_nonneg s)
  simpa only [m_decay_product] using H

theorem mD_absolute_summable {d:ℕ}{M s:ℝ}(hM:0≤M)(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    Summable (fun l:Fin d→ℕ=>‖mD l (zFun c)‖):=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (mD_exp_bound hM hs c hc)
    ((m_decay_level_summable (d:=d) hs).mul_left _)

theorem mD_total_bound {d:ℕ}{M s:ℝ}(hM:0≤M)(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    (∑' l:Fin d→ℕ,‖mD l (zFun c)‖)≤M*(yC s)^d*(∑' l:ℕ,mDecay s l)^d:=by
  have hS:=mD_absolute_summable hM hs c hc
  have hM' := (m_decay_level_summable (d:=d) hs).mul_left (M*(yC s)^d)
  calc
    _≤∑' l:Fin d→ℕ,M*(yC s)^d*mDecay s (mLevel l):=hS.tsum_le_tsum (mD_exp_bound hM hs c hc) hM'
    _=_:=by rw [tsum_mul_left,m_decay_level_total hs]

/-- Math Workspace anchor: h-1e6514d456b214f4
实际有限 dyadic 嵌套网格权重张量 D_l=⊗ Δ_li；单层权重等于原梯形差，真实多频基函数响应为各方向 Δ e_k 的乘积。由实际 mixed Fourier 绝对收敛交换有限采样，得到 M∏ b_li 和 M C_s^d 2^(−s|l|) 的原界，并证明全部层差绝对可和。 -/
theorem m_tensor_bounds {d:ℕ}{M s:ℝ}(hM:0≤M)(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    (∀ (l:Fin d→ℕ) (k:Fin d→ℤ),mD l (vBasis k)=mResponse l k) ∧
    (∀ l,‖mD l (zFun c)‖≤M*∏ i,yB s (l i)) ∧
    (∀ l,‖mD l (zFun c)‖≤M*(yC s)^d*mDecay s (mLevel l)) ∧
    Summable (fun l:Fin d→ℕ=>‖mD l (zFun c)‖) ∧
    (∑' l:Fin d→ℕ,‖mD l (zFun c)‖)≤M*(yC s)^d*(∑' l:ℕ,mDecay s l)^d:=
  ⟨mD_basis,mD_product_bound hs c hc,mD_exp_bound hM hs c hc,mD_absolute_summable hM hs c hc,mD_total_bound hM hs c hc⟩

/-- Math Workspace anchor: h-2b4a725fc4beeb69
完整配答：原零层精确和、正层 zeta 显式常数、C_s 统一界，真实差值张量 M∏ b_i 与 M C_s^d2^(−s|l|)，全层绝对可和及乘积几何总和上界。 -/
theorem m_ex2 {d:ℕ}{M s:ℝ}(hM:0≤M)(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    yB s 0=1+2*(∑' m:ℕ+,(1+((m:ℕ):ℝ))^(-s)) ∧ yB s 0≤1+2*yZeta s ∧
    (∀ l,yB s (l+1)≤2*∑' m:ℕ+,(1+((2^l:ℕ):ℝ)*((m:ℕ):ℝ))^(-s)) ∧
    (∀ l,yB s (l+1)≤(2:ℝ)^(s+1)*yZeta s*(2:ℝ)^(-s*((l+1:ℕ):ℝ))) ∧
    (∀ l,yB s l≤yC s*(2:ℝ)^(-s*(l:ℝ))) ∧
    (∀ l,‖mD l (zFun c)‖≤M*∏ i,yB s (l i)) ∧
    (∀ l,‖mD l (zFun c)‖≤M*(yC s)^d*mDecay s (mLevel l)) ∧
    Summable (fun l:Fin d→ℕ=>‖mD l (zFun c)‖) ∧
    (∑' l:Fin d→ℕ,‖mD l (zFun c)‖)≤M*(yC s)^d*(∑' l:ℕ,mDecay s l)^d:=
  ⟨y_zero_exact hs,y_zero_bound hs,y_succ_first hs,y_succ_bound hs,y_uniform_layer hs,
    mD_product_bound hs c hc,mD_exp_bound hM hs c hc,mD_absolute_summable hM hs c hc,mD_total_bound hM hs c hc⟩

end
end MathLibrary.ApproximationTheory.SmolyakTensorDifference
