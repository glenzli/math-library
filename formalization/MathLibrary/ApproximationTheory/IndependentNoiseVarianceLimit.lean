import MathLibrary.ApproximationTheory.IndependentNoiseVarianceConvolution
import MathLibrary.ApproximationTheory.MinimalLayerNoiseLimit

namespace MathLibrary.ApproximationTheory.IndependentNoiseVarianceLimit
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientDecay
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.MinimalLayerCountAsymptotic
open MathLibrary.ApproximationTheory.MinimalLayerNoiseBounds
open MathLibrary.ApproximationTheory.MinimalLayerNoiseLimit
open MathLibrary.ApproximationTheory.IndependentNoiseMoments
open MathLibrary.ApproximationTheory.IndependentNoiseVarianceConvolution
open Set Function Filter
open scoped BigOperators Classical Topology
noncomputable section

def ySquare (d t:ℕ):ℝ:=(2:ℝ)^t*kCoeff d t^2
def yJ (d:ℕ):ℝ:=∑' t:ℕ,ySquare d t

theorem y_square_nonneg (d t:ℕ):0≤ySquare d t:=by unfold ySquare;positivity

theorem y_square_summable {d:ℕ}(hd:0<d):Summable (ySquare d):=n_square_summable hd

theorem y_J_ge_one {d:ℕ}(hd:0<d):1≤yJ d:=by
  have h:∑ t∈({0}:Finset ℕ),ySquare d t≤yJ d:=
    (y_square_summable hd).sum_le_tsum _ (fun t _=>y_square_nonneg d t)
  simpa [ySquare,m_coeff_zero hd] using h

theorem y_limit_constant_pos {d:ℕ}(hd:0<d):0<rK d*yJ d:=
  mul_pos (r_K_pos d) (lt_of_lt_of_le zero_lt_one (y_J_ge_one hd))

theorem y_dominating_summable {d:ℕ}(hd:0<d):
    Summable (fun t:ℕ=>uC d*ySquare d t):=(y_square_summable hd).mul_left _

theorem y_dominating_bound (d L t:ℕ)(hL:1≤L):
    ‖uB d L t*ySquare d t‖≤uC d*ySquare d t:=by
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (u_B_nonneg d L t) (y_square_nonneg d t))]
  exact mul_le_mul_of_nonneg_right (u_B_bound d L t hL) (y_square_nonneg d t)

theorem y_term_limit {d:ℕ}(hd:0<d)(t:ℕ):
    Tendsto (fun L:ℕ=>uB d L t*ySquare d t) atTop (𝓝 (rK d*ySquare d t)):=
  (u_B_limit hd t).mul_const _

theorem y_scaled_tsum (d L:ℕ):
    (∑' t:ℕ,uB d L t*ySquare d t)=(2:ℝ)^L*wS d L/(L:ℝ)^(d-1):=by
  rw [tsum_eq_sum (s:=Finset.range (L+1)) (fun t ht=>by
    have h:¬t≤L:=fun h=>ht (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
    rw [uB,if_neg h,zero_mul]),x_scaled_S,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [uB,if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)),ySquare]
  ring

theorem y_variance_limit {d:ℕ}(hd:0<d):
    Tendsto (fun L:ℕ=>(2:ℝ)^L*wS d L/(L:ℝ)^(d-1)) atTop (𝓝 (rK d*yJ d)):=by
  have H:=tendsto_tsum_of_dominated_convergence
    (f:=fun L t:ℕ=>uB d L t*ySquare d t)
    (g:=fun t:ℕ=>rK d*ySquare d t)
    (bound:=fun t:ℕ=>uC d*ySquare d t)
    (y_dominating_summable hd) (y_term_limit hd)
    (by
      filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
      exact fun t=>y_dominating_bound d L t hL)
  have hsum:(∑' t:ℕ,rK d*ySquare d t)=rK d*yJ d:=by rw [tsum_mul_left,yJ]
  rw [hsum] at H
  exact H.congr' (Eventually.of_forall (y_scaled_tsum d))

/-- Math Workspace anchor: h-6a30b2a569bcd40e
真实J_d=Σ 2^t c_{d,t}²可和、J≥1，实际最小层归一计数固定t极限与统一有界，真实方差权重平方和wS经可数支配收敛得精确2^LwS/L^(d−1)→K_dJ_d。 -/
theorem y_variance_limit_complete {d:ℕ}(hd:0<d):
    yJ d=(∑' t:ℕ,(2:ℝ)^t*kCoeff d t^2) ∧
    Summable (fun t:ℕ=>(2:ℝ)^t*kCoeff d t^2) ∧ 1≤yJ d ∧ 0<rK d*yJ d ∧
    (∀ t:ℕ,Tendsto (fun L:ℕ=>pB d (L-t)/(L:ℝ)^(d-1)) atTop (𝓝 (rK d))) ∧
    (∀ L t:ℕ,1≤L→0≤uB d L t ∧ uB d L t≤uC d) ∧
    Summable (fun t:ℕ=>uC d*ySquare d t) ∧
    (∀ L t:ℕ,1≤L→ ‖uB d L t*ySquare d t‖≤uC d*ySquare d t) ∧
    (∀ L:ℕ,(∑' t:ℕ,uB d L t*ySquare d t)=(2:ℝ)^L*wS d L/(L:ℝ)^(d-1)) ∧
    Tendsto (fun L:ℕ=>(2:ℝ)^L*wS d L/(L:ℝ)^(d-1)) atTop (𝓝 (rK d*yJ d)):=
  ⟨rfl,n_square_summable hd,y_J_ge_one hd,y_limit_constant_pos hd,t_B_shift_limit hd,
    fun L t hL=>⟨u_B_nonneg d L t,u_B_bound d L t hL⟩,y_dominating_summable hd,
    y_dominating_bound d,y_scaled_tsum d,y_variance_limit hd⟩

end
end MathLibrary.ApproximationTheory.IndependentNoiseVarianceLimit
