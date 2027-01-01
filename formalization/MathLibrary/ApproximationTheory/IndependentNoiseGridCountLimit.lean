import MathLibrary.ApproximationTheory.IndependentNoiseGridCount
import MathLibrary.ApproximationTheory.MinimalLayerNoiseLimit

namespace MathLibrary.ApproximationTheory.IndependentNoiseGridCountLimit
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.MinimalLayerCountAsymptotic
open MathLibrary.ApproximationTheory.MinimalLayerNoiseLimit
open MathLibrary.ApproximationTheory.IndependentNoiseGridCount
open Set Function Filter Asymptotics
open scoped BigOperators Classical Topology
noncomputable section

theorem half_geometric_sum :
    HasSum (fun t : ℕ => (1/2 : ℝ)^t) 2 := by
  have H := hasSum_geometric_of_norm_lt_one
    (show ‖(1/2 : ℝ)‖ < 1 by rw [Real.norm_eq_abs]; norm_num)
  convert H using 1
  norm_num

theorem true_count_scaled_tsum (d L : ℕ) :
    (∑' t : ℕ, uB d L t * (1/2:ℝ)^t) =
      (rN d L : ℝ) / (2:ℝ)^L / (L:ℝ)^(d-1) := by
  rw [tsum_eq_sum (s:=Finset.range (L+1)) (fun t ht=>by
    have h:¬t≤L:=fun h=>ht (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
    rw [uB,if_neg h,zero_mul]),entire_grid_count_scaled,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (2:ℝ)≠0)),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [uB,if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
  ring

theorem true_count_normalized_limit {d : ℕ} (hd : 0 < d) :
    Tendsto (fun L : ℕ => (rN d L : ℝ) / (2:ℝ)^L / (L:ℝ)^(d-1))
      atTop (𝓝 (2*rK d)) := by
  have H:=tendsto_tsum_of_dominated_convergence
    (f:=fun L t:ℕ=>uB d L t*(1/2:ℝ)^t)
    (g:=fun t:ℕ=>rK d*(1/2:ℝ)^t)
    (bound:=fun t:ℕ=>uC d*(1/2:ℝ)^t)
    (half_geometric_sum.summable.mul_left (uC d))
    (fun t=>(u_B_limit hd t).mul_const ((1/2:ℝ)^t))
    (by
      filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
      intro t
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (u_B_nonneg d L t) (by positivity))]
      exact mul_le_mul_of_nonneg_right (u_B_bound d L t hL) (by positivity))
  have hsum:(∑' t:ℕ,rK d*(1/2:ℝ)^t)=2*rK d:=by
    rw [tsum_mul_left,half_geometric_sum.tsum_eq]
    ring
  rw [hsum] at H
  exact H.congr' (Eventually.of_forall (true_count_scaled_tsum d))

theorem true_count_asymptotic {d : ℕ} (hd : 0 < d) :
    (fun L : ℕ => (rN d L : ℝ)) ~[atTop]
      (fun L : ℕ => 2*rK d*(2:ℝ)^L*(L:ℝ)^(d-1)) := by
  have hK : 0 < 2*rK d := mul_pos (by norm_num) (r_K_pos d)
  have hn : ∀ᶠ L : ℕ in atTop, 2*rK d*(2:ℝ)^L*(L:ℝ)^(d-1) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
    exact (mul_pos (mul_pos hK (pow_pos (by norm_num) _))
      (pow_pos (by exact_mod_cast (show 0<L by omega)) _)).ne'
  rw [isEquivalent_iff_tendsto_one hn]
  have H : Tendsto (fun L : ℕ => ((rN d L : ℝ)/(2:ℝ)^L/(L:ℝ)^(d-1))/(2*rK d)) atTop (𝓝 1) := by
    simpa [hK.ne'] using (true_count_normalized_limit hd).div_const (2*rK d)
  exact H.congr' (Eventually.of_forall (fun L=>by simp only [Pi.div_apply,div_eq_mul_inv,mul_inv_rev];ring))

/-- Math Workspace anchor: h-594362a699cdadde
固定正维数，真实完整公共网格点数N_{d,L} ∼ 2K_d·2^L·L^{d−1}，系数严格为正。 -/
theorem true_count_asymptotic_complete {d : ℕ} (hd : 0 < d) :
    0 < 2*rK d ∧
    (∀ t : ℕ, Tendsto (fun L : ℕ => uB d L t) atTop (𝓝 (rK d))) ∧
    Summable (fun t : ℕ => uC d*(1/2:ℝ)^t) ∧
    Tendsto (fun L : ℕ => (rN d L : ℝ)/(2:ℝ)^L/(L:ℝ)^(d-1)) atTop (𝓝 (2*rK d)) ∧
    ((fun L : ℕ => (rN d L : ℝ)) ~[atTop]
      (fun L : ℕ => 2*rK d*(2:ℝ)^L*(L:ℝ)^(d-1))) :=
  ⟨mul_pos (by norm_num) (r_K_pos d),u_B_limit hd,
    half_geometric_sum.summable.mul_left _,true_count_normalized_limit hd,true_count_asymptotic hd⟩

end
end MathLibrary.ApproximationTheory.IndependentNoiseGridCountLimit
