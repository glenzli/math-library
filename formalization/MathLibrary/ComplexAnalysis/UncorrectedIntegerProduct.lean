import MathLibrary.ComplexAnalysis.LocallyUniformHolomorphicLimits
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology BigOperators Classical

noncomputable section

/-- Math Workspace anchor: h-fe04c1e270cbbab2 -/
def uncorrectedIntegerPartial (N : ℕ) (z : ℂ) : ℂ :=
  ∏ n ∈ Finset.range N, (1-z/((n:ℂ)+1))

private theorem uncorrected_real_factor_pos {x : ℝ} (_hx : 0<x) (hx1 : x<1) (n : ℕ) :
    0 < 1-x/((n:ℝ)+1) := by
  have hd : (0:ℝ)<(n:ℝ)+1 := by positivity
  have hb : x/((n:ℝ)+1)<1 := (div_lt_iff₀ hd).mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  linarith

/-- Math Workspace anchor: h-fe04c1e270cbbab2 -/
theorem uncorrectedInteger_real_log_sum_le {x : ℝ} (hx : 0<x) (hx1 : x<1) (N : ℕ) :
    (∑ n ∈ Finset.range N, Real.log (1-x/((n:ℝ)+1))) ≤
      -x * (∑ n ∈ Finset.range N, (1/((n:ℝ)+1))) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have h := Real.log_le_sub_one_of_pos (uncorrected_real_factor_pos hx hx1 n)
  convert h using 1
  ring

/-- Math Workspace anchor: h-fe04c1e270cbbab2 -/
theorem uncorrectedInteger_real_log_sum_tendsto {x : ℝ} (hx : 0<x) (hx1 : x<1) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, Real.log (1-x/((n:ℝ)+1))) atTop atBot := by
  have ht : Tendsto (fun N : ℕ => -x * (∑ n ∈ Finset.range N, (1/((n:ℝ)+1)))) atTop atBot :=
    Filter.Tendsto.neg_mul_atTop (neg_neg_of_pos hx) tendsto_const_nhds Real.tendsto_sum_range_one_div_nat_succ_atTop
  exact tendsto_atBot_mono (uncorrectedInteger_real_log_sum_le hx hx1) ht

/-- Math Workspace anchor: h-fe04c1e270cbbab2 -/
theorem uncorrectedInteger_real_partial_formula {x : ℝ} (hx : 0<x) (hx1 : x<1) (N : ℕ) :
    ‖uncorrectedIntegerPartial N (x:ℂ)‖ = Real.exp (∑ n ∈ Finset.range N,
      Real.log (1-x/((n:ℝ)+1))) := by
  unfold uncorrectedIntegerPartial
  rw [norm_prod,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro n hn
  rw [Real.exp_log (uncorrected_real_factor_pos hx hx1 n)]
  have he : (1:ℂ)-(x:ℂ)/((n:ℂ)+1) = ((1-x/((n:ℝ)+1):ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.norm_real,Real.norm_of_nonneg (uncorrected_real_factor_pos hx hx1 n).le]

/-- Math Workspace anchor: h-fe04c1e270cbbab2 -/
theorem uncorrectedInteger_real_partial_tendsto_zero {x : ℝ} (hx : 0<x) (hx1 : x<1) :
    Tendsto (fun N => uncorrectedIntegerPartial N (x:ℂ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [uncorrectedInteger_real_partial_formula hx hx1]
  exact Real.tendsto_exp_atBot.comp (uncorrectedInteger_real_log_sum_tendsto hx hx1)

/-- Math Workspace anchor: h-fe04c1e270cbbab2 -/
theorem uncorrectedInteger_partial_origin (N : ℕ) : uncorrectedIntegerPartial N 0=1 := by
  simp [uncorrectedIntegerPartial]

/-- Math Workspace anchor: h-fe04c1e270cbbab2 -/
theorem uncorrectedInteger_no_locally_uniform :
    ¬ ∃ P : ℂ→ℂ, TendstoLocallyUniformlyOn uncorrectedIntegerPartial P atTop univ := by
  rintro ⟨P,hP⟩
  have hF : ∀ N, DifferentiableOn ℂ (uncorrectedIntegerPartial N) univ := by
    intro N; unfold uncorrectedIntegerPartial
    exact DifferentiableOn.fun_finset_prod fun n _ => ((differentiable_id.div_const ((n:ℂ)+1)).const_sub 1).differentiableOn
  have hD := differentiableOn_univ.mp (hP.differentiableOn (Filter.Eventually.of_forall hF) isOpen_univ)
  have hz : P 0=1 := by
    have h := hP.tendsto_at (mem_univ (0:ℂ))
    simp_rw [uncorrectedInteger_partial_origin] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hzero : ∀ x : ℝ, 0<x → x<1 → P (x:ℂ)=0 := by
    intro x hx hx1
    exact tendsto_nhds_unique (hP.tendsto_at (mem_univ (x:ℂ))) (uncorrectedInteger_real_partial_tendsto_zero hx hx1)
  let a : ℕ→ℝ := fun n => 1/((n:ℝ)+2)
  have ha : Tendsto a atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    have he : a = (fun n : ℕ => 1/((((n+1):ℕ):ℝ)+1)) := by
      funext n; dsimp [a]; push_cast; ring_nf
    rw [he]
    exact h
  have hcast : Tendsto (fun n => (a n:ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp ha
  have hlim := (hD.continuous.tendsto (0:ℂ)).comp hcast
  have hall : ∀ n, P (a n:ℂ)=0 := by
    intro n; apply hzero (a n) (by dsimp [a]; positivity)
    dsimp [a]; rw [div_lt_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  change Tendsto (fun n => P (a n:ℂ)) atTop (𝓝 (P 0)) at hlim
  simp_rw [hall] at hlim
  exact zero_ne_one ((tendsto_nhds_unique hlim tendsto_const_nhds).symm.trans hz)

end
end MathLibrary.ComplexAnalysis
