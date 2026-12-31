import MathLibrary.MathematicalControl.ScalarPassiveForcedEnergy
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# An invisible constant state in an output-dissipating interconnection
-/

namespace MathLibrary.MathematicalControl

open Filter Matrix MeasureTheory Set
open scoped Topology

/-- Adding the constant coordinate changes the first storage but does not change its rate.
Math Workspace anchor: h-072c2bcc80a89744. -/
theorem passive_hidden_first_storage_rate (a : ℝ) (x z u : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (-a * x t + u t) t) (hz : HasDerivAt z 0 t) :
    HasDerivAt (fun s => (x s ^ 2 + z s ^ 2) / 2) (u t * x t - a * x t ^ 2) t := by
  convert ((hx.pow 2).add (hz.pow 2)).div_const 2 using 1
  norm_num
  ring

private theorem scalar_passive_supply_bound (a d y : ℝ) (ha : 0 < a) :
    d * y ≤ (1 / (2 * a)) * d ^ 2 + (a / 2) * y ^ 2 := by
  have hpos : 0 < 2 * a := by positivity
  have hscale : (2 * a) * ((1 / (2 * a)) * d ^ 2 + (a / 2) * y ^ 2) = d ^ 2 + (a * y) ^ 2 := by
    field_simp [ha.ne']
  apply le_of_mul_le_mul_left _ hpos
  rw [hscale]
  nlinarith only [sq_nonneg (d - a * y)]

/-- The hidden state contributes to initial and final energy while the output bound stays the same.
Math Workspace anchor: h-072c2bcc80a89744. -/
theorem passive_hidden_output_energy_bound {T : ℝ} (hT : 0 ≤ T) (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (x₁ x₂ z d₁ d₂ : ℝ → ℝ) (hx₁ : AbsolutelyContinuousOnInterval x₁ 0 T)
    (hx₂ : AbsolutelyContinuousOnInterval x₂ 0 T) (hz : AbsolutelyContinuousOnInterval z 0 T)
    (hd₁ : MemLp d₁ 2 (volume.restrict (Ioc 0 T))) (hd₂ : MemLp d₂ 2 (volume.restrict (Ioc 0 T)))
    (hode : ∀ᵐ t ∂volume, t ∈ Icc 0 T →
      HasDerivAt x₁ (-a₁ * x₁ t + d₁ t - x₂ t) t ∧ HasDerivAt x₂ (-a₂ * x₂ t + d₂ t + x₁ t) t ∧
        HasDerivAt z 0 t) :
    let V := fun t => (x₁ t ^ 2 + z t ^ 2) / 2 + x₂ t ^ 2 / 2
    V T + (a₁ / 2) * (∫ t in 0..T, x₁ t ^ 2) + (a₂ / 2) * (∫ t in 0..T, x₂ t ^ 2) ≤
      V 0 + (1 / (2 * a₁)) * (∫ t in 0..T, d₁ t ^ 2) + (1 / (2 * a₂)) * (∫ t in 0..T, d₂ t ^ 2) := by
  let V (t : ℝ) := (x₁ t ^ 2 + z t ^ 2) / 2 + x₂ t ^ 2 / 2
  let q (t : ℝ) := (1 / (2 * a₁)) * d₁ t ^ 2 + (1 / (2 * a₂)) * d₂ t ^ 2
  change V T + _ + _ ≤ V 0 + _ + _
  have hV : AbsolutelyContinuousOnInterval V 0 T := by
    simpa [V, pow_two, div_eq_mul_inv, mul_comm] using
      ((((hx₁.fun_mul hx₁).add (hz.fun_mul hz)).const_mul (2 : ℝ)⁻¹).add
        ((hx₂.fun_mul hx₂).const_mul (2 : ℝ)⁻¹))
  have hxi₁ := (hx₁.continuousOn.pow 2).intervalIntegrable (μ := volume)
  have hxi₂ := (hx₂.continuousOn.pow 2).intervalIntegrable (μ := volume)
  have hdi₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hd₁.integrable_sq
  have hdi₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hd₂.integrable_sq
  have hq₁ := hdi₁.const_mul (1 / (2 * a₁))
  have hq₂ := hdi₂.const_mul (1 / (2 * a₂))
  have hq : IntervalIntegrable q volume 0 T := hq₁.add hq₂
  have hbound : ∀ᵐ t ∂volume, t ∈ Icc 0 T →
      deriv V t ≤ q t - (a₁ / 2) * x₁ t ^ 2 - (a₂ / 2) * x₂ t ^ 2 := by
    filter_upwards [hode] with t h ht
    obtain ⟨h₁, h₂, hconst⟩ := h ht
    have hs₁ := passive_hidden_first_storage_rate a₁ x₁ z (fun s => d₁ s - x₂ s) t
      (by convert h₁ using 1; ring) hconst
    have hs₂ := scalar_passive_component_storage_hasDerivAt a₂ x₂ (fun s => d₂ s + x₁ s) t
      (by convert h₂ using 1; ring)
    have hv : HasDerivAt V (d₁ t * x₁ t + d₂ t * x₂ t - a₁ * x₁ t ^ 2 - a₂ * x₂ t ^ 2) t := by
      convert hs₁.add hs₂ using 1
      ring
    rw [hv.deriv]
    dsimp [q]
    linarith only [scalar_passive_supply_bound a₁ (d₁ t) (x₁ t) ha₁,
      scalar_passive_supply_bound a₂ (d₂ t) (x₂ t) ha₂]
  have h := integrate_scalar_passive_rate hT hV hq hxi₁ hxi₂ hbound
  change _ ≤ V 0 + ∫ t in 0..T, (1 / (2 * a₁)) * d₁ t ^ 2 + (1 / (2 * a₂)) * d₂ t ^ 2 at h
  rw [intervalIntegral.integral_add hq₁ hq₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  linarith only [h]

/-- At zero external input the visible states converge to zero and the hidden state retains its initial value.
Math Workspace anchor: h-072c2bcc80a89744. -/
theorem passive_hidden_zero_input_limit (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (x₁ z x₂ : ℝ → ℝ)
    (h₁ : ∀ t ≥ 0, HasDerivAt x₁ (-a₁ * x₁ t - x₂ t) t)
    (h₂ : ∀ t ≥ 0, HasDerivAt x₂ (-a₂ * x₂ t + x₁ t) t)
    (hz : ∀ t ≥ 0, HasDerivAt z 0 t) :
    Tendsto (fun t => (x₁ t, z t, x₂ t)) atTop (𝓝 (0, z 0, 0)) := by
  obtain ⟨k, hk, hdecay⟩ := scalar_passive_signed_exponential_decay a₁ a₂ ha₁ ha₂ x₁ x₂ h₁ h₂
  have htime : Tendsto (fun t : ℝ => k * t) atTop atTop := Tendsto.const_mul_atTop hk tendsto_id
  have hdecay' : Tendsto (fun t : ℝ => Real.exp (-k * t) * (x₁ 0 ^ 2 + x₂ 0 ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, zero_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp htime).mul_const (x₁ 0 ^ 2 + x₂ 0 ^ 2)
  have hv₁ : Tendsto (fun t => x₁ t ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun t => sq_nonneg _) ?_ hdecay'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linarith only [hdecay t ht, sq_nonneg (x₂ t)]
  have hv₂ : Tendsto (fun t => x₂ t ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun t => sq_nonneg _) ?_ hdecay'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linarith only [hdecay t ht, sq_nonneg (x₁ t)]
  have hx₁ : Tendsto x₁ atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hv₁)
  have hx₂ : Tendsto x₂ atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hv₂)
  have hz_eq (t : ℝ) (ht : 0 ≤ t) : z t = z 0 := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Ici (0 : ℝ)) (C := 0)
      (fun s hs => (hz s hs).differentiableAt) (fun s hs => by rw [(hz s hs).deriv]; simp)
      (convex_Ici _) (le_refl (0 : ℝ)) ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))
  have hzlim : Tendsto z atTop (𝓝 (z 0)) := by
    refine (tendsto_const_nhds (x := z 0)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hz_eq t ht).symm
  exact hx₁.prodMk_nhds (hzlim.prodMk_nhds hx₂)

/-- In the order (x₁,z,x₂), the middle axis is a nonzero invisible eigenvector with eigenvalue zero.
Math Workspace anchor: h-072c2bcc80a89744. -/
theorem passive_hidden_zero_eigenvector (a₁ a₂ : ℝ) :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![-(a₁ : ℂ), 0, -1; 0, 0, 0; 1, 0, -(a₂ : ℂ)]
    let C : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 1]
    let v : Fin 3 → ℂ := ![0, 1, 0]
    v ≠ 0 ∧ A *ᵥ v = (0 : ℂ) • v ∧ C *ᵥ v = 0 ∧ 0 ≤ (0 : ℂ).re := by
  dsimp only
  refine ⟨?_, ?_, ?_, by simp⟩
  · intro h
    have h' := congrFun h (1 : Fin 3)
    norm_num at h'
  · ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  · ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

end MathLibrary.MathematicalControl
