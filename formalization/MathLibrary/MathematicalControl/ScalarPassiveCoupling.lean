import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dissipation in the signed interconnection of scalar passive components
-/

namespace MathLibrary.MathematicalControl

open Filter Set
open scoped Topology

/-- With output x, the scalar component has storage rate ux − ax².
Math Workspace anchor: h-130c4120e8edd78e. -/
theorem scalar_passive_component_storage_hasDerivAt (a : ℝ) (x u : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (-a * x t + u t) t) :
    HasDerivAt (fun s => x s ^ 2 / 2) (u t * x t - a * x t ^ 2) t := by
  convert (hx.pow 2).div_const 2 using 1
  norm_num
  ring

/-- In the signed zero-input loop the two internal power transfers cancel exactly.
Math Workspace anchor: h-130c4120e8edd78e. -/
theorem scalar_passive_signed_energy_hasDerivAt (a₁ a₂ : ℝ) (x₁ x₂ : ℝ → ℝ) (t : ℝ)
    (h₁ : HasDerivAt x₁ (-a₁ * x₁ t - x₂ t) t) (h₂ : HasDerivAt x₂ (-a₂ * x₂ t + x₁ t) t) :
    HasDerivAt (fun s => (x₁ s ^ 2 + x₂ s ^ 2) / 2) (-a₁ * x₁ t ^ 2 - a₂ * x₂ t ^ 2) t := by
  convert ((h₁.pow 2).add (h₂.pow 2)).div_const 2 using 1
  norm_num
  ring

/-- The squared Euclidean state norm decays exponentially for all positive damping coefficients.
Math Workspace anchor: h-130c4120e8edd78e. -/
theorem scalar_passive_signed_exponential_decay (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (x₁ x₂ : ℝ → ℝ)
    (h₁ : ∀ t ≥ 0, HasDerivAt x₁ (-a₁ * x₁ t - x₂ t) t)
    (h₂ : ∀ t ≥ 0, HasDerivAt x₂ (-a₂ * x₂ t + x₁ t) t) :
    ∃ k > 0, ∀ t ≥ 0, x₁ t ^ 2 + x₂ t ^ 2 ≤ Real.exp (-k * t) * (x₁ 0 ^ 2 + x₂ 0 ^ 2) := by
  let k := 2 * min a₁ a₂
  let V (t : ℝ) := (x₁ t ^ 2 + x₂ t ^ 2) / 2
  let W (t : ℝ) := Real.exp (k * t) * V t
  refine ⟨k, mul_pos (by norm_num) (lt_min ha₁ ha₂), ?_⟩
  have hV (t : ℝ) (ht : 0 ≤ t) := scalar_passive_signed_energy_hasDerivAt a₁ a₂ x₁ x₂ t (h₁ t ht) (h₂ t ht)
  have hW (t : ℝ) (ht : 0 ≤ t) : HasDerivAt W
      (Real.exp (k * t) * k * V t + Real.exp (k * t) * (-a₁ * x₁ t ^ 2 - a₂ * x₂ t ^ 2)) t := by
    simpa only [W, V, id_eq, mul_one] using (((hasDerivAt_id t).const_mul k).exp.mul (hV t ht))
  have hanti : AntitoneOn W (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht => (hW t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hW t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hW t (interior_subset ht)).deriv]
      have hmin₁ := mul_le_mul_of_nonneg_right (min_le_left a₁ a₂) (sq_nonneg (x₁ t))
      have hmin₂ := mul_le_mul_of_nonneg_right (min_le_right a₁ a₂) (sq_nonneg (x₂ t))
      have hrate : k * V t + (-a₁ * x₁ t ^ 2 - a₂ * x₂ t ^ 2) ≤ 0 := by
        dsimp [k, V]
        nlinarith only [hmin₁, hmin₂]
      calc
        _ = Real.exp (k * t) * (k * V t + (-a₁ * x₁ t ^ 2 - a₂ * x₂ t ^ 2)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hrate
  intro t ht
  have hw : Real.exp (k * t) * V t ≤ V 0 := by
    simpa only [W, mul_zero, Real.exp_zero, one_mul] using hanti (le_refl (0 : ℝ)) ht ht
  have hx : V t ≤ Real.exp (-k * t) * V 0 := by
    rw [neg_mul, Real.exp_neg]
    exact (le_inv_mul_iff₀ (Real.exp_pos _)).2 hw
  dsimp [V] at hx
  nlinarith only [hx]

/-- With damping one quarter, every scalar trajectory for a constant input has the stated steady response.
Math Workspace anchor: h-130c4120e8edd78e. -/
theorem scalar_passive_quarter_steady_response (u : ℝ) (x : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (-(1 / 4 : ℝ) * x t + u) t) : Tendsto x atTop (𝓝 (4 * u)) := by
  let F (t : ℝ) := Real.exp (t / 4) * (x t - 4 * u)
  have hF (t : ℝ) : HasDerivAt F 0 t := by
    convert (((hasDerivAt_id t).div_const (4 : ℝ)).exp.mul ((hx t).sub_const (4 * u))) using 1
    simp only [id_eq]
    ring
  have hformula (t : ℝ) : x t = 4 * u + (x 0 - 4 * u) * Real.exp (-(t / 4)) := by
    have hconst : F t = F 0 := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) t 0
    have hdiff : x t - 4 * u = (x 0 - 4 * u) * Real.exp (-(t / 4)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
      simpa only [F, zero_div, Real.exp_zero, one_mul, mul_comm] using hconst
    linarith only [hdiff]
  have htime : Tendsto (fun t : ℝ => t / 4) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (show (0 : ℝ) < 4 by norm_num)).2 tendsto_id
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp htime
  have hlim : Tendsto (fun t : ℝ => 4 * u + (x 0 - 4 * u) * Real.exp (-(t / 4))) atTop (𝓝 (4 * u)) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      (tendsto_const_nhds (x := 4 * u)).add (he.const_mul (x 0 - 4 * u))
  exact hlim.congr (fun t => (hformula t).symm)

end MathLibrary.MathematicalControl
