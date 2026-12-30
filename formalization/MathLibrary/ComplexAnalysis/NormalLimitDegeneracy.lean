import MathLibrary.ComplexAnalysis.LocallyUniformHolomorphicLimits
import Mathlib.Analysis.SpecificLimits.Basic

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter Function
open scoped Topology

noncomputable section

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
def escapingZeroFamily (n : ℕ) (z : ℂ) : ℂ := z-1+1/((n:ℂ)+1)

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
def escapingZeroPoint (n : ℕ) : ℂ := 1-1/((n:ℂ)+1)

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
theorem escapingZeroFamily_zero_iff (n : ℕ) (z : ℂ) :
    escapingZeroFamily n z=0 ↔ z=escapingZeroPoint n := by
  unfold escapingZeroFamily escapingZeroPoint
  constructor
  · intro h
    linear_combination h
  · intro h
    rw [h]; ring

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
theorem escapingZeroPoint_inside (n : ℕ) : escapingZeroPoint n∈ball (0:ℂ) 1 := by
  have hp : 0<(1:ℝ)/((n:ℝ)+1) := by positivity
  have hl : (1:ℝ)/((n:ℝ)+1)≤1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  apply mem_ball_zero_iff.mpr
  have he : escapingZeroPoint n=(((1-1/((n:ℝ)+1)):ℝ):ℂ) := by
    simp [escapingZeroPoint]
  rw [he,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
theorem escapingZeroPoint_limit : Tendsto escapingZeroPoint atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => (1:ℂ)-1/((n:ℂ)+1)) atTop (𝓝 1)
  simpa using (tendsto_const_nhds (x:=(1:ℂ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
theorem escapingZeroFamily_holomorphic (n : ℕ) : Differentiable ℂ (escapingZeroFamily n) := by
  unfold escapingZeroFamily
  fun_prop

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
theorem escapingZeroFamily_uniform_limit :
    TendstoUniformly escapingZeroFamily (fun z : ℂ => z-1) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h : Tendsto (fun n : ℕ => ‖1/((n:ℂ)+1)‖) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℂ)).norm
  filter_upwards [h.eventually (Iio_mem_nhds hε)] with n hn z
  rw [dist_eq_norm]
  have he : z-1-escapingZeroFamily n z= -(1/((n:ℂ)+1)) := by unfold escapingZeroFamily; ring
  rw [he,norm_neg]
  exact hn

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
theorem escapingZeroFamily_locally_uniform_limit :
    TendstoLocallyUniformlyOn escapingZeroFamily (fun z : ℂ => z-1) atTop (ball (0:ℂ) 1) :=
  escapingZeroFamily_uniform_limit.tendstoUniformlyOn.tendstoLocallyUniformlyOn

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
theorem escapingZeroFamily_limit_nonzero {z : ℂ} (hz : z∈ball (0:ℂ) 1) : z-1≠0 := by
  intro h
  have he : z=1 := sub_eq_zero.mp h
  rw [he,mem_ball_zero_iff,norm_one] at hz
  exact (lt_irrefl 1 hz)

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
theorem boundary_one_no_containing_closed_disk {a : ℂ} {r : ℝ}
    (h : (1:ℂ)∈closedBall a r) : ¬closedBall a r ⊆ ball (0:ℂ) 1 := by
  intro hsub
  have hh := mem_ball_zero_iff.mp (hsub h)
  simp at hh

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
def collapsingInjectiveFamily (n : ℕ) (z : ℂ) : ℂ := (1+z)/((n:ℂ)+1)

private theorem posNatDenominator_ne (n : ℕ) : (n:ℂ)+1≠0 := by
  exact_mod_cast (show n+1≠0 by omega)

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
theorem collapsingInjectiveFamily_holomorphic (n : ℕ) :
    Differentiable ℂ (collapsingInjectiveFamily n) := by
  unfold collapsingInjectiveFamily
  fun_prop

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
theorem collapsingInjectiveFamily_injective (n : ℕ) : Injective (collapsingInjectiveFamily n) := by
  intro x y h
  have he : 1+x=1+y := (div_left_inj' (posNatDenominator_ne n)).mp h
  exact add_left_cancel he

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
theorem collapsingInjectiveFamily_nonzero (n : ℕ) {z : ℂ} (hz : z∈ball (0:ℂ) 1) :
    collapsingInjectiveFamily n z≠0 := by
  unfold collapsingInjectiveFamily
  apply div_ne_zero ?_ (posNatDenominator_ne n)
  intro he
  have he' : z=-(1:ℂ) := by linear_combination he
  rw [he',mem_ball_zero_iff,norm_neg,norm_one] at hz
  exact (lt_irrefl 1 hz)

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
theorem collapsingInjectiveFamily_uniform_limit :
    TendstoUniformlyOn collapsingInjectiveFamily (fun _ : ℂ => (0:ℂ)) atTop (ball (0:ℂ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h : Tendsto (fun n : ℕ => 2 * ‖1/((n:ℂ)+1)‖) atTop (𝓝 0) := by
    have h' : Tendsto (fun n : ℕ => ‖1/((n:ℂ)+1)‖) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℂ)).norm
    simpa using h'.const_mul 2
  filter_upwards [h.eventually (Iio_mem_nhds hε)] with n hn z hz
  rw [dist_eq_norm,zero_sub,norm_neg]
  have hnorm : ‖1+z‖≤2 := by
    have hz' := mem_ball_zero_iff.mp hz
    have hh := norm_add_le (1:ℂ) z
    rw [norm_one] at hh
    linarith
  calc
    _ = ‖1+z‖*‖1/((n:ℂ)+1)‖ := by
      rw [collapsingInjectiveFamily,norm_div,norm_div,norm_one]
      ring
    _ ≤ 2 * ‖1/((n:ℂ)+1)‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ < ε := hn

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
theorem collapsingInjectiveFamily_locally_uniform_limit :
    TendstoLocallyUniformlyOn collapsingInjectiveFamily (fun _ : ℂ => (0:ℂ)) atTop (ball (0:ℂ) 1) :=
  collapsingInjectiveFamily_uniform_limit.tendstoLocallyUniformlyOn

/-- Math Workspace anchor: h-9b8fb7ac234fb932 -/
theorem holomorphic_limit_derivative_lower {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (ht : TendstoLocallyUniformlyOn F f atTop U)
    {a : ℂ} (ha : a∈U) {η : ℝ} (hη : 0<η) (hbound : ∀ n, η≤‖deriv (F n) a‖) :
    η≤‖deriv f a‖ ∧ ¬∃ c : ℂ, EqOn f (fun _ => c) U := by
  have hd := (ht.deriv (Filter.Eventually.of_forall hF) hU).tendsto_at ha
  have hd' : Tendsto (fun n => ‖deriv (F n) a‖) atTop (𝓝 ‖deriv f a‖) := hd.norm
  have hlow : η≤‖deriv f a‖ := ge_of_tendsto hd' (Filter.Eventually.of_forall hbound)
  refine ⟨hlow,?_⟩
  rintro ⟨c,hc⟩
  have hzero := hc.deriv hU ha
  rw [deriv_const] at hzero
  rw [hzero,norm_zero] at hlow
  linarith

end
end MathLibrary.ComplexAnalysis
