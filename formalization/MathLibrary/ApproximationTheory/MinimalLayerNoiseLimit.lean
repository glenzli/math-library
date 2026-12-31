import MathLibrary.ApproximationTheory.MinimalLayerNoiseBounds
import Mathlib.Analysis.Normed.Group.Tannery

namespace MathLibrary.ApproximationTheory.MinimalLayerNoiseLimit
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SparseMergedNoiseGain
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientDecay
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.MinimalLayerCountAsymptotic
open MathLibrary.ApproximationTheory.MinimalLayerNoiseConvolution
open MathLibrary.ApproximationTheory.MinimalLayerNoiseBounds
open Set Function Filter Asymptotics
open scoped BigOperators Classical Topology
noncomputable section

def uB (d L t:ℕ):ℝ:=if t≤L then pB d (L-t)/(L:ℝ)^(d-1) else 0
def uC (d:ℕ):ℝ:=rU d*(2:ℝ)^(d-1)
def uLimit (d:ℕ):ℝ:=rK d*tS d

theorem u_C_pos (d:ℕ):0<uC d:=by
  have hU:0<rU d:=lt_of_lt_of_le zero_lt_one (r_U_one d)
  unfold uC
  positivity

theorem u_limit_pos {d:ℕ}(hd:0<d):0<uLimit d:=by
  exact mul_pos (r_K_pos d) (lt_of_lt_of_le zero_lt_one (t_S_ge_one hd))

theorem u_B_nonneg (d L t:ℕ):0≤uB d L t:=by
  unfold uB
  split_ifs
  · exact div_nonneg (r_B_nonneg d (L-t)) (by positivity)
  · exact le_rfl

theorem u_B_bound (d L t:ℕ)(hL:1≤L):uB d L t≤uC d:=by
  unfold uB
  split_ifs with ht
  · have hL1:1≤(L:ℝ):=by exact_mod_cast hL
    have hLpos:0<(L:ℝ):=by linarith
    apply (div_le_iff₀ (pow_pos hLpos _)).mpr
    calc
      _≤rU d*((L:ℝ)+1)^(d-1):=t_B_shift_bound d L t
      _≤rU d*(2*(L:ℝ))^(d-1):=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
          ((r_U_one d).trans' zero_le_one)
      _=_:=by rw [uC,mul_pow,mul_assoc]
  · exact (u_C_pos d).le

theorem u_B_limit {d:ℕ}(hd:0<d)(t:ℕ):Tendsto (fun L:ℕ=>uB d L t) atTop (𝓝 (rK d)):=by
  apply (t_B_shift_limit hd t).congr'
  filter_upwards [eventually_ge_atTop t] with L hL
  rw [uB,if_pos hL]

theorem u_T_tsum (d L:ℕ):
    (∑' t:ℕ,uB d L t*|kCoeff d t|)=sT d L/(L:ℝ)^(d-1):=by
  rw [tsum_eq_sum (s:=Finset.range (L+1)) (fun t ht=>by
    have h:¬t≤L:=fun h=>ht (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
    rw [uB,if_neg h,zero_mul]),s_T_reverse,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [uB,if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
  ring

theorem u_T_limit {d:ℕ}(hd:0<d):
    Tendsto (fun L:ℕ=>sT d L/(L:ℝ)^(d-1)) atTop (𝓝 (uLimit d)):=by
  have H:=tendsto_tsum_of_dominated_convergence
    (f:=fun L t:ℕ=>uB d L t*|kCoeff d t|)
    (g:=fun t:ℕ=>rK d*|kCoeff d t|)
    (bound:=fun t:ℕ=>uC d*|kCoeff d t|)
    ((n_coeff_abs_summable hd).mul_left (uC d))
    (fun t=>(u_B_limit hd t).mul_const |kCoeff d t|)
    (by
      filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
      intro t
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (u_B_nonneg d L t) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_right (u_B_bound d L t hL) (abs_nonneg _))
  have hsum:(∑' t:ℕ,rK d*|kCoeff d t|)=uLimit d:=by rw [tsum_mul_left,uLimit,tS]
  rw [hsum] at H
  exact H.congr' (Eventually.of_forall (u_T_tsum d))

theorem u_T_equiv {d:ℕ}(hd:0<d):
    (fun L:ℕ=>sT d L) ~[atTop] (fun L:ℕ=>uLimit d*(L:ℝ)^(d-1)):=by
  have hK:=u_limit_pos hd
  have hz:∀ᶠ L:ℕ in atTop,uLimit d*(L:ℝ)^(d-1)≠0:=by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
    exact (mul_pos hK (pow_pos (by exact_mod_cast (show 0<L by omega)) _)).ne'
  rw [isEquivalent_iff_tendsto_one hz]
  have H:Tendsto (fun L:ℕ=>(sT d L/(L:ℝ)^(d-1))/uLimit d) atTop (𝓝 1):=by
    simpa [hK.ne'] using (u_T_limit hd).div_const (uLimit d)
  exact H.congr' (Eventually.of_forall (fun L=>by simp only [Pi.div_apply,div_eq_mul_inv,mul_inv_rev];ring))

/-- Math Workspace anchor: h-793d3f6e1da5ecec
真实移位归一计数uB在t>L时置零、L>=1统一有界，已验证逐项趋K及真实∑|c|可和；标准可数支配收敛给实际T/L^(d−1)→K_d Σ|c|，常数严格正，真实固定规则渐近等价而非所有算法下界。 -/
theorem u_noise_limit_complete {d:ℕ}(hd:0<d):
    (∀ L t:ℕ,L<t→uB d L t=0) ∧
    (∀ L t:ℕ,1≤L→0≤uB d L t ∧ uB d L t≤uC d) ∧
    (∀ t:ℕ,Tendsto (fun L:ℕ=>uB d L t) atTop (𝓝 (rK d))) ∧
    Summable (fun t:ℕ=>uC d*|kCoeff d t|) ∧
    (∀ L:ℕ,(∑' t:ℕ,uB d L t*|kCoeff d t|)=sT d L/(L:ℝ)^(d-1)) ∧
    0<uLimit d ∧
    Tendsto (fun L:ℕ=>sT d L/(L:ℝ)^(d-1)) atTop
      (𝓝 (rK d*∑' t:ℕ,|kCoeff d t|)) ∧
    ((fun L:ℕ=>sT d L) ~[atTop] (fun L:ℕ=>uLimit d*(L:ℝ)^(d-1))):=
  ⟨fun _ _ h=>if_neg (not_le.mpr h),fun L t h=>⟨u_B_nonneg d L t,u_B_bound d L t h⟩,
    u_B_limit hd,(n_coeff_abs_summable hd).mul_left _,u_T_tsum d,u_limit_pos hd,u_T_limit hd,u_T_equiv hd⟩

-- One different normalized linear rule: one point, coefficient 1.
-- This only illustrates the lack of a universal noise lower bound, not comparable accuracy.
def uSingleRule {d:ℕ}(x:Fin d→ℝ)(f:(Fin d→ℝ)→ℂ):ℂ:=f x
def uSingleErrors {d:ℕ}(x:Fin d→ℝ)(f:(Fin d→ℝ)→ℂ)(δ:ℝ):Set ℝ:=
  {e | ∃ η:(Fin d→ℝ)→ℝ,|η x|≤δ ∧
    e=‖uSingleRule x (fun y=>f y+(η y:ℂ))-uSingleRule x f‖}

theorem u_single_error_eq {d:ℕ}(x:Fin d→ℝ)(f:(Fin d→ℝ)→ℂ)(η:(Fin d→ℝ)→ℝ):
    ‖uSingleRule x (fun y=>f y+(η y:ℂ))-uSingleRule x f‖=|η x|:=by
  simp only [uSingleRule,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]

theorem u_single_maximum {d:ℕ}(x:Fin d→ℝ)(f:(Fin d→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ):
    IsGreatest (uSingleErrors x f δ) δ:=by
  refine ⟨⟨fun _=>δ,(abs_of_nonneg hδ).le,?_⟩,?_⟩
  · rw [u_single_error_eq,abs_of_nonneg hδ]
  · rintro _ ⟨η,hη,rfl⟩
    rw [u_single_error_eq]
    exact hη

theorem u_single_gain_vanishes {d:ℕ}(hd:2≤d):
    Tendsto (fun L:ℕ=>(1:ℝ)/(L:ℝ)^(d-1)) atTop (𝓝 0):=by
  have h:Tendsto (fun L:ℕ=>(L:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_nhds_zero_nat
  simpa only [one_div,inv_pow,zero_pow (by omega:d-1≠0)] using h.pow (d-1)

/-- Math Workspace anchor: h-fb39453340fa13a7
完整配答4：实际公共节点合并权重绝对和T，真实逐点实噪声上界和显式符号噪声取等，两有限分层卷积、固定移位极限、统一有界、可和性、实际DCT正渐近常数；另一个常数精确单点线性规则噪声系数1，d>=2归一极限0，说明结果仅针对固定规则而非一般算法。 -/
theorem u_ex4 {d:ℕ}(hd:0<d):
    (∀ L:ℕ,∀ f:(Fin d→ℝ)→ℂ,∀ δ:ℝ,0≤δ→
      (∀ η:(Fin d→ℝ)→ℝ,(∀ x∈rGrid d L,|η x|≤δ)→
        ‖oA L (fun x=>f x+(η x:ℂ))-oA L f‖≤δ*sT d L) ∧
      (∀ x:Fin d→ℝ,|sRealNoise L δ x|=δ) ∧
      ‖oA L (fun x=>f x+(sRealNoise L δ x:ℂ))-oA L f‖=δ*sT d L ∧
      IsGreatest (sRealErrors L f δ) (δ*sT d L)) ∧
    (∀ L:ℕ,sT d L=∑ x∈rGrid d L,|bWeight L x|) ∧
    (∀ L:ℕ,sT d L=∑ q∈Finset.range (L+1),pB d q*|kCoeff d (L-q)|) ∧
    (∀ L:ℕ,sT d L=∑ t∈Finset.range (L+1),pB d (L-t)*|kCoeff d t|) ∧
    (∀ t:ℕ,Tendsto (fun L:ℕ=>pB d (L-t)/(L:ℝ)^(d-1)) atTop (𝓝 (rK d))) ∧
    (∀ L t:ℕ,1≤L→uB d L t≤uC d) ∧
    Summable (fun t:ℕ=>|kCoeff d t|) ∧
    0<uLimit d ∧
    Tendsto (fun L:ℕ=>sT d L/(L:ℝ)^(d-1)) atTop
      (𝓝 (rK d*∑' t:ℕ,|kCoeff d t|)) ∧
    (∀ x:Fin d→ℝ,∀ f:(Fin d→ℝ)→ℂ,∀ δ:ℝ,0≤δ→ IsGreatest (uSingleErrors x f δ) δ) ∧
    (2≤d→ Tendsto (fun L:ℕ=>(1:ℝ)/(L:ℝ)^(d-1)) atTop (𝓝 0)):=by
  refine ⟨?_,fun _=>rfl,s_T_convolution d,s_T_reverse d,t_B_shift_limit hd,u_B_bound d,
    n_coeff_abs_summable hd,u_limit_pos hd,u_T_limit hd,fun x f _ h=>u_single_maximum x f h,u_single_gain_vanishes⟩
  intro L f δ hδ
  exact ⟨fun η hη=>s_real_noise_bound L f η hη,s_real_noise_sign L hδ,
    s_real_noise_attains L f hδ,s_real_maximum L f hδ⟩

end
end MathLibrary.ApproximationTheory.MinimalLayerNoiseLimit
