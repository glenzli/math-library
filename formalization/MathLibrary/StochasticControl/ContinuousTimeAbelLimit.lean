import MathLibrary.StochasticControl.ContinuousTimeAverageBias
import MathLibrary.StochasticControl.ContinuousTimeGeneratorResidual

/-! The discounted gain and relative bias limits for the finite controlled generator. -/

open scoped Topology
open Filter Set

namespace MathLibrary.StochasticControl.ContinuousTime.RateControl

open AverageCost

noncomputable section

universe u v
variable {S : Type u} [Fintype S] [Nonempty S] (m : RateControl.{u, v} S)
variable {Λ : ℝ} (hΛ : 0 < Λ) (bound : ∀ i a, m.exitRate i a ≤ Λ)

omit [Nonempty S] in
private theorem generatorMinimum_add_const (w : S → ℝ) (r : ℝ) (i : S) :
    m.generatorMinimum (fun x => r + w x) i = m.generatorMinimum w i := by
  simp only [generatorMinimum, generatorAction, add_sub_add_left_eq_sub]

omit [Nonempty S] in
/-- Math Workspace anchor: h-a1ec621f63f705fb

The original gain-plus-bias trial table has precisely the negative discount times bias residual. -/
theorem gain_bias_trial_residual {ρ : ℝ} (hρ : 0 < ρ) (g : ℝ) (h : S → ℝ)
    (hh : ∀ i, g = m.generatorMinimum h i) :
    m.generatorResidual ρ (fun i => g / ρ + h i) = fun i => -ρ * h i := by
  funext i
  rw [generatorResidual, m.generatorMinimum_add_const, ← hh i, mul_add, mul_div_cancel₀ _ hρ.ne']
  ring

include hΛ bound in
/-- Math Workspace anchor: h-a1ec621f63f705fb

Both source sup norm estimates hold for the actual generator equation solution. -/
theorem discounted_gain_error {ρ : ℝ} (hρ : 0 < ρ) (g : ℝ) (h v : S → ℝ)
    (hh : ∀ i, g = m.generatorMinimum h i) (hv : ∀ i, ρ * v i = m.generatorMinimum v i) :
    Discounted.sup_norm (v - fun i => g / ρ + h i) ≤ Discounted.sup_norm h ∧
      Discounted.sup_norm (fun i => ρ * v i - g) ≤ 2 * ρ * Discounted.sup_norm h := by
  let w (i : S) := g / ρ + h i
  have hscaled : Discounted.sup_norm (fun i => -ρ * h i) / ρ ≤ Discounted.sup_norm h := by
    apply (div_le_iff₀ hρ).mpr
    rw [mul_comm (Discounted.sup_norm h)]
    apply Discounted.sup_norm_le
    intro i
    rw [abs_mul, abs_neg, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left (Discounted.abs_le_sup_norm h i) hρ.le
  have hw : Discounted.sup_norm (v - w) ≤ Discounted.sup_norm h := by
    have hr := m.generatorResidual_error_bound hρ hΛ bound hv w
    rw [Discounted.sup_norm_sub_symm, show m.generatorResidual ρ w = (fun i => -ρ * h i) from
      m.gain_bias_trial_residual hρ g h hh] at hr
    exact hr.trans hscaled
  refine ⟨hw, ?_⟩
  apply Discounted.sup_norm_le
  intro i
  have hi : ρ * v i - g = ρ * ((v - w) i + h i) := by
    change ρ * v i - g = ρ * (v i - (g / ρ + h i) + h i)
    field_simp [hρ.ne']
    ring
  rw [hi, abs_mul, abs_of_pos hρ]
  calc
    _ ≤ ρ * (|(v - w) i| + |h i|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hρ.le
    _ ≤ ρ * (Discounted.sup_norm h + Discounted.sup_norm h) :=
      mul_le_mul_of_nonneg_left
        (add_le_add ((Discounted.abs_le_sup_norm (v - w) i).trans hw) (Discounted.abs_le_sup_norm h i)) hρ.le
    _ = _ := by ring

include hΛ bound in
/-- Math Workspace anchor: h-a1ec621f63f705fb

Multiplying the discounted values by the real discount gives uniform convergence to the unit-time gain. -/
theorem discounted_gain_tendsto (g : ℝ) (h : S → ℝ) (v : ℝ → S → ℝ)
    (hh : ∀ i, g = m.generatorMinimum h i)
    (hv : ∀ ρ > 0, ∀ i, ρ * v ρ i = m.generatorMinimum (v ρ) i) :
    Tendsto (fun ρ i => ρ * v ρ i) (𝓝[Ioi 0] (0 : ℝ)) (𝓝 (fun _ => g)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hle : ∀ᶠ ρ : ℝ in 𝓝[Ioi 0] 0,
      dist (fun i => ρ * v ρ i) (fun _ => g) ≤ 2 * ρ * Discounted.sup_norm h := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ρ hρ
    rw [dist_eq_sup_norm_sub]
    exact (m.discounted_gain_error hΛ bound hρ g h (v ρ) hh (hv ρ hρ)).2
  have ht : Tendsto (fun ρ : ℝ => 2 * ρ * Discounted.sup_norm h) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun ρ : ℝ => 2 * ρ * Discounted.sup_norm h) := by fun_prop
    simpa only [mul_zero, zero_mul] using hc.tendsto (0 : ℝ)
  exact tendsto_const_nhds.squeeze' (ht.mono_left nhdsWithin_le_nhds)
    (Eventually.of_forall fun _ => dist_nonneg) hle

omit [Nonempty S] in
/-- Math Workspace anchor: h-b73354ec129ef790

The original discounted operator equals the undiscounted one multiplied by the clock discount. -/
theorem uniformized_discount_bellman_scale {ρ : ℝ} (hρ : 0 < ρ) (w : S → ℝ) :
    Discounted.bellman (m.uniformizedStage ρ hΛ bound) (uniformizedDiscount ρ Λ) w =
      fun i => uniformizedDiscount ρ Λ * average_bellman (m.uniformizedStage 0 hΛ bound) w i := by
  let β := uniformizedDiscount ρ Λ
  let M := m.uniformizedStage 0 hΛ bound
  let N := m.uniformizedStage ρ hΛ bound
  have hβ := (uniformizedDiscount_bounds hρ hΛ).1
  funext i
  have he (a : m.Action i) : Discounted.action_value N β w i a = β * M.action_value w i a := by
    rw [Discounted.action_value_eq]
    change m.cost i a / (ρ + Λ) + Λ / (ρ + Λ) * (m.uniformizedRow hΛ i a (bound i a)).mean w =
      Λ / (ρ + Λ) * (m.cost i a / (0 + Λ) + (m.uniformizedRow hΛ i a (bound i a)).mean w)
    field_simp [(add_pos hρ hΛ).ne', hΛ.ne']
    ring
  obtain ⟨a, ha⟩ := Discounted.exists_minimizing_action N β w i
  obtain ⟨b, hb⟩ := M.exists_minimizer w i
  change Discounted.bellman N β w i = β * M.bellman w i
  refine le_antisymm ?_ ?_
  · exact (Discounted.bellman_le N β w i b).trans_eq ((he b).trans (congrArg (β * ·) hb))
  · rw [← ha, he a]
    exact mul_le_mul_of_nonneg_left (M.bellman_le w i a) hβ

private theorem abel_span_scale {k : ℝ} (hk : 0 ≤ k) (f : S → ℝ) :
    span (fun i => k * f i) ≤ k * span f := by
  apply span_le_iff_pairwise.mpr
  intro i j
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (coordinate_diff_le_span f i j) hk

/-- Math Workspace anchor: h-b73354ec129ef790

The centered discounted bias has the original span error and denominator. -/
theorem discounted_relative_bias_span_bound {ν : Distribution S} {ε ρ : ℝ}
    (hν : CommonMinorization (m.uniformizedStage 0 hΛ bound) ν ε) (hρ : 0 < ρ)
    (g : ℝ) (h v : S → ℝ) (z : S) (hz : h z = 0)
    (hh : ∀ i, g = m.generatorMinimum h i) (hv : ∀ i, ρ * v i = m.generatorMinimum v i) :
    let β := uniformizedDiscount ρ Λ
    span (normalize z v - h) ≤ ((1 - β) / (1 - β * (1 - ε))) * span h := by
  let M := m.uniformizedStage 0 hΛ bound
  let T := relative_bellman M z
  let H := normalize z v
  let β := uniformizedDiscount ρ Λ
  let b (i : S) := β * h i
  obtain ⟨hβ, hβ₁⟩ := uniformizedDiscount_bounds hρ hΛ
  have hfix : T h = h :=
    (normalized_solution_is_fixed hz ((m.average_generator_equation_iff hΛ bound g h).mpr hh)).1
  have hV := (m.uniformized_fixed_point_iff hρ hΛ bound v).mpr hv
  rw [m.uniformized_discount_bellman_scale hΛ bound hρ v] at hV
  have hsplit : H + (fun _ => v z) = v := by
    funext i
    exact sub_add_cancel (v i) (v z)
  have hT := average_bellman_add_const M H (v z)
  rw [hsplit] at hT
  have hEq (i : S) : β * (average_bellman M H i + v z) = v i := by
    have hi := congrFun hT i
    have hv' := congrFun hV i
    change average_bellman M v i = average_bellman M H i + v z at hi
    change β * average_bellman M v i = v i at hv'
    rwa [hi] at hv'
  have hH : H = (fun i => β * T H i) := by
    funext i
    change v i - v z = β * (average_bellman M H i - average_bellman M H z)
    nlinarith only [hEq i, hEq z]
  have ha : span (H - b) ≤ β * span (T H - T h) := by
    have he : H - b = fun i => β * (T H - T h) i := by
      funext i
      change H i - β * h i = β * (T H i - T h i)
      rw [hfix, congrFun hH i]
      ring
    rw [he]
    exact abel_span_scale hβ _
  have hb : span (b - h) ≤ (1 - β) * span h := by
    rw [span_sub_comm b h]
    have he : h - b = fun i => (1 - β) * h i := by
      funext i
      change h i - β * h i = _
      ring
    rw [he]
    exact abel_span_scale (sub_nonneg.mpr hβ₁.le) _
  have htri : span (H - h) ≤ span (H - b) + span (b - h) := by
    have hsplit' : H - h = (H - b) + (b - h) := by
      funext i
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [hsplit']
    exact span_add_le _ _
  have hc := relative_bellman_contraction hν z H h
  have hmain : span (H - h) ≤ β * (1 - ε) * span (H - h) + (1 - β) * span h :=
    htri.trans ((add_le_add ha hb).trans (add_le_add (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hc hβ) le_rfl))
  have hβe : β * (1 - ε) ≤ β :=
    (mul_le_mul_of_nonneg_left (sub_le_self 1 hν.pos.le) hβ).trans_eq (mul_one _)
  have hp : 0 < 1 - β * (1 - ε) := sub_pos.mpr (hβe.trans_lt hβ₁)
  change span (H - h) ≤ (1 - β) / (1 - β * (1 - ε)) * span h
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).mpr
  nlinarith only [hmain]

include hΛ in
private theorem bias_error_ratio {ε ρ : ℝ} (hρ : 0 < ρ) :
    let β := uniformizedDiscount ρ Λ
    (1 - β) / (1 - β * (1 - ε)) = ρ / (ρ + Λ * ε) := by
  let β := uniformizedDiscount ρ Λ
  have hsum : 0 < ρ + Λ := add_pos hρ hΛ
  have ha : 1 - β = ρ / (ρ + Λ) := by
    dsimp only [β, uniformizedDiscount]
    field_simp [hsum.ne']
    ring
  have hb : 1 - β * (1 - ε) = (ρ + Λ * ε) / (ρ + Λ) := by
    dsimp only [β, uniformizedDiscount]
    field_simp [hsum.ne']
    ring
  change (1 - β) / (1 - β * (1 - ε)) = _
  rw [ha, hb, div_div_div_cancel_right₀ hsum.ne']

omit [Nonempty S] in
/-- Math Workspace anchor: h-b73354ec129ef790

The reference-normalized discounted value converges in the sup metric to the normalized average bias. -/
theorem discounted_relative_bias_tendsto {ν : Distribution S} {ε : ℝ}
    (hν : CommonMinorization (m.uniformizedStage 0 hΛ bound) ν ε) (g : ℝ) (h : S → ℝ)
    (z : S) (hz : h z = 0) (v : ℝ → S → ℝ)
    (hh : ∀ i, g = m.generatorMinimum h i)
    (hv : ∀ ρ > 0, ∀ i, ρ * v ρ i = m.generatorMinimum (v ρ) i) :
    Tendsto (fun ρ => normalize z (v ρ)) (𝓝[Ioi 0] (0 : ℝ)) (𝓝 h) := by
  letI : Nonempty S := ⟨z⟩
  have hΛε := mul_pos hΛ hν.pos
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hle : ∀ᶠ ρ : ℝ in 𝓝[Ioi 0] 0, dist (normalize z (v ρ)) h ≤ ρ / (Λ * ε) * span h := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ρ hρ
    have hpos : 0 < ρ := hρ
    rw [dist_eq_sup_norm_sub]
    have hdiff : (normalize z (v ρ) - h) z = 0 := by simp [hz]
    have he := m.discounted_relative_bias_span_bound hΛ bound hν hpos g h (v ρ) z hz hh (hv ρ hpos)
    have hratio := bias_error_ratio (ε := ε) hΛ hpos
    dsimp only at he hratio
    rw [hratio] at he
    refine (sup_norm_le_span_at_zero hdiff).trans (he.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hpos.le hΛε (le_add_of_nonneg_left hpos.le)) (span_nonneg h)
  have ht : Tendsto (fun ρ : ℝ => ρ / (Λ * ε) * span h) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun ρ : ℝ => ρ / (Λ * ε) * span h) := by fun_prop
    simpa only [zero_div, zero_mul] using hc.tendsto (0 : ℝ)
  exact tendsto_const_nhds.squeeze' (ht.mono_left nhdsWithin_le_nhds)
    (Eventually.of_forall fun _ => dist_nonneg) hle

end

end MathLibrary.StochasticControl.ContinuousTime.RateControl
