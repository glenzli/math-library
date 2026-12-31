import MathLibrary.ApproximationTheory.MinimalLayerNoiseConvolution
import MathLibrary.ApproximationTheory.MinimalLayerCountAsymptotic
import MathLibrary.ApproximationTheory.MinimalLayerCoefficientDecay

namespace MathLibrary.ApproximationTheory.MinimalLayerNoiseBounds
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientDecay
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.MinimalLayerCountAsymptotic
open MathLibrary.ApproximationTheory.MinimalLayerNoiseConvolution
open Set Function Filter
open scoped BigOperators Classical Topology
noncomputable section

def tS (d:ℕ):ℝ:=∑' t:ℕ,|kCoeff d t|

theorem t_S_ge_one {d:ℕ}(hd:0<d):1≤tS d:=by
  have H:∑ t∈({0}:Finset ℕ),|kCoeff d t|≤tS d:=
    (n_coeff_abs_summable hd).sum_le_tsum _ (fun t _=>abs_nonneg _)
  simpa [m_coeff_zero hd] using H

theorem t_abs_coeff_zero {d:ℕ}(hd:0<d):|kCoeff d 0|=1:=by rw [m_coeff_zero hd,abs_one]

theorem t_T_lower {d:ℕ}(hd:0<d)(L:ℕ):pB d L≤sT d L:=by
  rw [s_T_reverse]
  have H:pB d (L-0)*|kCoeff d 0|≤∑ t∈Finset.range (L+1),pB d (L-t)*|kCoeff d t|:=
    Finset.single_le_sum (fun t _=>mul_nonneg (r_B_nonneg d (L-t)) (abs_nonneg _))
      (Finset.mem_range.mpr (Nat.zero_lt_succ L))
  simpa only [Nat.sub_zero,t_abs_coeff_zero hd,mul_one] using H

theorem t_B_shift_bound (d L t:ℕ):pB d (L-t)≤rU d*((L:ℝ)+1)^(d-1):=by
  have hL:((L-t:ℕ):ℝ)≤(L:ℝ):=by exact_mod_cast Nat.sub_le L t
  have H:((L-t:ℕ):ℝ)+1≤(L:ℝ)+1:=by linarith
  exact (r_B_upper d (L-t)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) H _) ((r_U_one d).trans' zero_le_one))

theorem t_T_upper {d:ℕ}(hd:0<d)(L:ℕ):
    sT d L≤rU d*((L:ℝ)+1)^(d-1)*tS d:=by
  rw [s_T_reverse]
  calc
    _≤∑ t∈Finset.range (L+1),rU d*((L:ℝ)+1)^(d-1)*|kCoeff d t|:=
      Finset.sum_le_sum (fun t _=>mul_le_mul_of_nonneg_right (t_B_shift_bound d L t) (abs_nonneg _))
    _=rU d*((L:ℝ)+1)^(d-1)*∑ t∈Finset.range (L+1),|kCoeff d t|:=by rw [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left
      ((n_coeff_abs_summable hd).sum_le_tsum _ (fun t _=>abs_nonneg _))
      (mul_nonneg ((r_U_one d).trans' zero_le_one) (by positivity))

theorem t_shift_ratio_limit (t:ℕ):
    Tendsto (fun L:ℕ=>((L-t:ℕ):ℝ)/(L:ℝ)) atTop (𝓝 1):=by
  have H:Tendsto (fun L:ℕ=>1-(t:ℝ)/(L:ℝ)) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (t:ℝ))
  apply H.congr'
  filter_upwards [eventually_ge_atTop (t+1)] with L hL
  have he:t≤L:=by omega
  have hL0:(L:ℝ)≠0:=ne_of_gt (by exact_mod_cast (show 0<L by omega))
  rw [Nat.cast_sub he,sub_div,div_self hL0]

theorem t_B_shift_limit {d:ℕ}(hd:0<d)(t:ℕ):
    Tendsto (fun L:ℕ=>pB d (L-t)/(L:ℝ)^(d-1)) atTop (𝓝 (rK d)):=by
  have h0:Tendsto (fun L:ℕ=>pB d (L-t)/((L-t:ℕ):ℝ)^(d-1)) atTop (𝓝 (rK d)):=
    (r_B_limit hd).comp (tendsto_sub_atTop_nat t)
  have H:Tendsto (fun L:ℕ=>pB d (L-t)/((L-t:ℕ):ℝ)^(d-1)*
    (((L-t:ℕ):ℝ)/(L:ℝ))^(d-1)) atTop (𝓝 (rK d)):=by
    simpa only [one_pow,mul_one] using h0.mul ((t_shift_ratio_limit t).pow (d-1))
  apply H.congr'
  filter_upwards [eventually_ge_atTop (t+1)] with L hL
  have hL0:((L-t:ℕ):ℝ)≠0:=ne_of_gt (by exact_mod_cast (show 0<L-t by omega))
  rw [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ hL0)]

theorem t_T_order_upper_lower {d:ℕ}(hd:0<d):
    ∃ a b:ℝ,0<a ∧ 0<b ∧ ∀ᶠ L:ℕ in atTop,
      a*(L:ℝ)^(d-1)≤sT d L ∧ sT d L≤b*(L:ℝ)^(d-1):=by
  have hK:=r_K_pos d
  have hU:0<rU d:=lt_of_lt_of_le zero_lt_one (r_U_one d)
  have hS:0<tS d:=lt_of_lt_of_le zero_lt_one (t_S_ge_one hd)
  refine ⟨rK d/2,rU d*(2:ℝ)^(d-1)*tS d,by positivity,by positivity,?_⟩
  have hh:rK d/2<rK d:=by linarith
  filter_upwards [(tendsto_order.mp (r_B_limit hd)).1 _ hh,eventually_ge_atTop (1:ℕ)] with L hB hL
  have hLpos:0<(L:ℝ):=by exact_mod_cast (show 0<L by omega)
  have hL1:1≤(L:ℝ):=by exact_mod_cast hL
  have hLp:0<(L:ℝ)^(d-1):=pow_pos hLpos _
  constructor
  · exact (le_of_lt ((lt_div_iff₀ hLp).mp hB)).trans (t_T_lower hd L)
  · calc
      _≤rU d*((L:ℝ)+1)^(d-1)*tS d:=t_T_upper hd L
      _≤rU d*(2*(L:ℝ))^(d-1)*tS d:=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hU.le) hS.le
      _=_:=by rw [mul_pow];ring

/-- Math Workspace anchor: h-c47410bf03ac5215
实际T有限卷积中c_{d,0}=1，故T≥b_{d,L}；真实绝对系数可和，实际b_{d,L−t}增长上界给T≤C_d (1+L)^(d−1)Σ|c|，匹配正上下增长常数；固定任意t，真实极限 b_{d,L−t}/L^(d−1)→K_d。 -/
theorem t_noise_growth_complete {d:ℕ}(hd:0<d):
    |kCoeff d 0|=1 ∧ Summable (fun t:ℕ=>|kCoeff d t|) ∧
    (∀ L:ℕ,pB d L≤sT d L) ∧
    (∀ L t:ℕ,pB d (L-t)≤rU d*((L:ℝ)+1)^(d-1)) ∧
    (∀ L:ℕ,sT d L≤rU d*((L:ℝ)+1)^(d-1)*tS d) ∧
    (∃ a b:ℝ,0<a ∧ 0<b ∧ ∀ᶠ L:ℕ in atTop,
      a*(L:ℝ)^(d-1)≤sT d L ∧ sT d L≤b*(L:ℝ)^(d-1)) ∧
    (∀ t:ℕ,Tendsto (fun L:ℕ=>pB d (L-t)/(L:ℝ)^(d-1)) atTop (𝓝 (rK d))):=
  ⟨t_abs_coeff_zero hd,n_coeff_abs_summable hd,t_T_lower hd,t_B_shift_bound d,t_T_upper hd,
    t_T_order_upper_lower hd,t_B_shift_limit hd⟩

end
end MathLibrary.ApproximationTheory.MinimalLayerNoiseBounds
