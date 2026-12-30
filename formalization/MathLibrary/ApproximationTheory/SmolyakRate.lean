import MathLibrary.ApproximationTheory.SmolyakTail
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

namespace MathLibrary.ApproximationTheory.SmolyakRate
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakLayerBound
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakTail
open Set Function Filter
open scoped BigOperators Classical Topology
noncomputable section

def pTerm (d:ℕ)(s:ℝ)(j:ℕ):ℝ:=((j:ℝ)+1)^(d-1)*mDecay s j
def pK (d:ℕ)(s:ℝ):ℝ:=(yC s)^d/((d-1).factorial:ℝ)*∑' j:{j:ℕ // 0<j},pTerm d s j
def pShift (L:ℕ):{j:ℕ // 0<j}≃{n:ℕ // L<n} where
  toFun j:=⟨L+j,by have :=j.property;omega⟩
  invFun n:=⟨n-L,by have :=n.property;omega⟩
  left_inv j:=by ext;exact Nat.add_sub_cancel_left L j
  right_inv n:=by
    ext
    change L+((n:ℕ)-L)=(n:ℕ)
    have :=n.property
    omega
def pFactor (d L:ℕ)(s:ℝ):ℝ:=((L+d:ℕ):ℝ)^(d-1)/((d-1).factorial:ℝ)*mDecay s L

theorem p_decay_power (s:ℝ)(j:ℕ):mDecay s j=((2:ℝ)^(-s))^j:=by
  rw [mDecay,Real.rpow_mul (by norm_num:0≤(2:ℝ)),Real.rpow_natCast]

theorem p_decay_add (s:ℝ)(L j:ℕ):mDecay s (L+j)=mDecay s L*mDecay s j:=by
  simp only [p_decay_power,pow_add]

theorem p_q_pos (s:ℝ):0<(2:ℝ)^(-s):=Real.rpow_pos_of_pos (by norm_num) _

theorem p_q_lt_one {s:ℝ}(hs:1<s):(2:ℝ)^(-s)<1:=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem p_term_nonneg (d:ℕ)(s:ℝ)(j:ℕ):0≤pTerm d s j:=by
  unfold pTerm
  exact mul_nonneg (by positivity) (m_decay_nonneg s j)

theorem p_term_summable (d:ℕ){s:ℝ}(hs:1<s):Summable (pTerm d s):=by
  let q:ℝ:=(2:ℝ)^(-s)
  have hq:0<q:=p_q_pos s
  have hq':‖q‖<1:=by rw [Real.norm_eq_abs,abs_of_pos hq];exact p_q_lt_one hs
  have H:=summable_pow_mul_geometric_of_norm_lt_one (d-1) hq'
  have H':Summable (fun j:ℕ=>((j+1:ℕ):ℝ)^(d-1)*q^(j+1)):=
    H.comp_injective (i:=fun j:ℕ=>j+1) (by intro a b h;change a+1=b+1 at h;omega)
  apply (H'.mul_right q⁻¹).congr
  intro j
  unfold pTerm
  rw [p_decay_power]
  change (((j+1:ℕ):ℝ)^(d-1)*q^(j+1))*q⁻¹=((j:ℝ)+1)^(d-1)*q^j
  rw [Nat.cast_succ,pow_succ]
  field_simp [hq.ne']

theorem p_pos_term_summable (d:ℕ){s:ℝ}(hs:1<s):Summable (fun j:{j:ℕ // 0<j}=>pTerm d s j):=
  (p_term_summable d hs).subtype _

theorem p_K_nonneg (d:ℕ)(s:ℝ):0≤pK d s:=by
  unfold pK
  exact mul_nonneg (div_nonneg (pow_nonneg (m_C_nonneg s) _) (by positivity))
    (tsum_nonneg fun j=>p_term_nonneg d s j)

theorem p_choose_bound {d:ℕ}(hd:0<d)(L j:ℕ):
    (oCount d (L+j):ℝ)≤((L+d:ℕ):ℝ)^(d-1)*((j:ℝ)+1)^(d-1)/((d-1).factorial:ℝ):=by
  have hh:((L+j+d-1:ℕ):ℝ)≤((L+d:ℕ):ℝ)*((j:ℝ)+1):=by
    have h₀:L+j+d-1≤L+d+j:=by omega
    have h₁:1≤L+d:=by omega
    have h₂:j≤(L+d)*j:=by simpa only [one_mul] using Nat.mul_le_mul_right j h₁
    have h₃:L+d+j≤(L+d)*(j+1):=by rw [Nat.mul_add,Nat.mul_one];omega
    have h₄:L+j+d-1≤(L+d)*(j+1):=h₀.trans h₃
    exact_mod_cast h₄
  unfold oCount
  calc
    _≤((L+j+d-1:ℕ):ℝ)^(d-1)/((d-1).factorial:ℝ):=Nat.choose_le_pow_div (d-1) (L+j+d-1)
    _≤(((L+d:ℕ):ℝ)*((j:ℝ)+1))^(d-1)/((d-1).factorial:ℝ):=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh _) (by positivity)
    _=_:=by rw [mul_pow]

theorem p_choose_one (L j:ℕ):
    (oCount 1 (L+j):ℝ)=1 ∧
    (((L+1:ℕ):ℝ)^(1-1)*((j:ℝ)+1)^(1-1)/((1-1:ℕ).factorial:ℝ))=1:=by
  simp [oCount]

theorem p_shifted_tail (d L:ℕ)(s:ℝ):
    oTail d L s=∑' j:{j:ℕ // 0<j},(oCount d (L+j):ℝ)*mDecay s (L+j):=by
  unfold oTail
  exact ((pShift L).tsum_eq (fun n=> (oCount d n:ℝ)*mDecay s n)).symm

theorem p_shifted_summable {d L:ℕ}{s:ℝ}(hd:0<d)(hs:1<s):
    Summable (fun j:{j:ℕ // 0<j}=>(oCount d (L+j):ℝ)*mDecay s (L+j)):=
  (pShift L).summable_iff.mpr (o_tail_summable hd hs)

theorem p_factor_nonneg (d L:ℕ)(s:ℝ):0≤pFactor d L s:=by
  unfold pFactor
  exact mul_nonneg (by positivity) (m_decay_nonneg s L)

theorem p_shift_bound {d:ℕ}(hd:0<d)(L j:ℕ)(s:ℝ):
    (oCount d (L+j):ℝ)*mDecay s (L+j)≤pFactor d L s*pTerm d s j:=by
  have H:=mul_le_mul_of_nonneg_right (p_choose_bound hd L j) (m_decay_nonneg s (L+j))
  refine H.trans_eq ?_
  unfold pTerm pFactor
  rw [p_decay_add]
  ring

theorem p_tail_est {d L:ℕ}{s:ℝ}(hd:0<d)(hs:1<s):
    oTail d L s≤pFactor d L s*∑' j:{j:ℕ // 0<j},pTerm d s j:=by
  rw [p_shifted_tail]
  calc
    _≤∑' j:{j:ℕ // 0<j},pFactor d L s*pTerm d s j:=
      (p_shifted_summable (L:=L) hd hs).tsum_le_tsum
        (fun j=>p_shift_bound hd L j s) ((p_pos_term_summable d hs).mul_left _)
    _=_:=tsum_mul_left

theorem p_sparse_rate {d L:ℕ}{M s:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    ‖zI (zFun c)-oA L (zFun c)‖≤M*pK d s*((L+d:ℕ):ℝ)^(d-1)*mDecay s L:=by
  have hC:0≤M*(yC s)^d:=mul_nonneg hM (pow_nonneg (m_C_nonneg s) _)
  calc
    _≤M*(yC s)^d*oTail d L s:=o_sparse_error hd hM hs c hc
    _≤M*(yC s)^d*(pFactor d L s*∑' j:{j:ℕ // 0<j},pTerm d s j):=
      mul_le_mul_of_nonneg_left (p_tail_est hd hs) hC
    _=_:=by unfold pK pFactor;ring

/-- Math Workspace anchor: h-bb61f2f4b19c6986
真实显式 K_{d,s}=C_s^d/(d−1)! × 正整数多项式几何级数；精确尾移 n=L+j、隔板系数的阶乘上界、常数有限及稀疏积分误差 ≤ M K_{d,s}(L+d)^(d−1)2^(−sL)。 -/
theorem p_explicit_rate {d:ℕ}{M s:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    Summable (fun j:{j:ℕ // 0<j}=>(((j:ℕ):ℝ)+1)^(d-1)*mDecay s j) ∧
    pK d s=(yC s)^d/((d-1).factorial:ℝ)*
      (∑' j:{j:ℕ // 0<j},(((j:ℕ):ℝ)+1)^(d-1)*mDecay s j) ∧
    (∀ L j,(oCount d (L+j):ℝ)≤((L+d:ℕ):ℝ)^(d-1)*((j:ℝ)+1)^(d-1)/((d-1).factorial:ℝ)) ∧
    (∀ L,‖zI (zFun c)-oA L (zFun c)‖≤M*pK d s*((L+d:ℕ):ℝ)^(d-1)*mDecay s L):=
  ⟨p_pos_term_summable d hs,rfl,p_choose_bound hd,fun L=>p_sparse_rate (L:=L) hd hM hs c hc⟩

theorem p_response_binary {d:ℕ}(R:ℕ)(k:Fin d→ℤ):nResponse R k=0∨nResponse R k=1:=by
  by_cases h:∀ i,((2^R:ℕ):ℤ)∣k i
  · right
    unfold nResponse
    exact Finset.prod_eq_one (fun i _=>by rw [x_orth,if_pos (h i)])
  · left
    push Not at h
    obtain ⟨i,hi⟩:=h
    unfold nResponse
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [x_orth,if_neg hi])

/-- Math Workspace anchor: h-f5aea9304a914f09
完整题3配答：任意实际函数的矩形差值恒等式、真实 Fourier 乘子只能0或1，零频为一且非零频最终为零、主控积分极限、绝对可和全层总和、精确同层计数与二项尾和，阶乘上界和正整数多项式几何级数的精确显式 K 及最终速率。 -/
theorem p_ex3 {d:ℕ}{M s:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    (∀ R:ℕ,∀ f:(Fin d→ℝ)→ℂ,(∑ l∈nRect d R,mD l f)=nTensorQ R f) ∧
    (∀ R:ℕ,∀ k:Fin d→ℤ,nResponse R k=0∨nResponse R k=1) ∧
    (∀ R,nResponse R (0:Fin d→ℤ)=1) ∧
    (∀ k:Fin d→ℤ,k≠0→∀ᶠ R:ℕ in atTop,nResponse R k=0) ∧
    Tendsto (fun R:ℕ=>nTensorQ R (zFun c)) atTop (𝓝 (zI (zFun c))) ∧
    zI (zFun c)=c 0 ∧ Summable (fun l:Fin d→ℕ=>‖mD l (zFun c)‖) ∧
    zI (zFun c)=∑' l:Fin d→ℕ,mD l (zFun c) ∧
    (∀ n,Fintype.card (oLayer d n)=oCount d n) ∧
    (∀ L,‖zI (zFun c)-oA L (zFun c)‖≤M*(yC s)^d*oTail d L s) ∧
    (∀ L j,(oCount d (L+j):ℝ)≤((L+d:ℕ):ℝ)^(d-1)*((j:ℝ)+1)^(d-1)/((d-1).factorial:ℝ)) ∧
    (∀ L j,(oCount 1 (L+j):ℝ)=1) ∧
    Summable (fun j:{j:ℕ // 0<j}=>pTerm d s j) ∧
    pK d s=(yC s)^d/((d-1).factorial:ℝ)*(∑' j:{j:ℕ // 0<j},pTerm d s j) ∧
    (∀ L,‖zI (zFun c)-oA L (zFun c)‖≤M*pK d s*((L+d:ℕ):ℝ)^(d-1)*mDecay s L):=
  ⟨n_rectangle_identity,p_response_binary,n_response_zero,fun _ hk=>n_response_eventual_zero hk,
    nQ_limit hs c hc,z_integral hs c hc,mD_absolute_summable hM hs c hc,(nD_integral_sum hM hs c hc).tsum_eq.symm,
    o_layer_card hd,fun L=>o_sparse_error (L:=L) hd hM hs c hc,
    p_choose_bound hd,fun L j=>(p_choose_one L j).1,p_pos_term_summable d hs,rfl,
    fun L=>p_sparse_rate (L:=L) hd hM hs c hc⟩

end
end MathLibrary.ApproximationTheory.SmolyakRate
