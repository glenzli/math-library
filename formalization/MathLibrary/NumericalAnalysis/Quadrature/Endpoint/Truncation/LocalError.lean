import MathLibrary.NumericalAnalysis.Quadrature.Endpoint.PowerSubstitution.ChangeOfVariables
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Error incurred by deleting the interval next to a singular endpoint -/

open Asymptotics Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.Endpoint

noncomputable section

/-- The mass removed by dropping the segment from zero to `h`. -/
def cutoffMass (r : ℝ) (v : ℝ → ℝ) (h : ℝ) : ℝ := ∫ x in (0 : ℝ)..h, x ^ r * v x

private theorem restrict_from_unit {f : ℝ → ℝ} {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (integrable : IntervalIntegrable f volume 0 1) : IntervalIntegrable f volume 0 h := by
  apply integrable.mono_set'
  rw [uIoc_of_le hh.1, uIoc_of_le zero_le_one]
  exact Ioc_subset_Ioc_right hh.2

private theorem weighted_integrable {r h : ℝ} {v : ℝ → ℝ} (hr : -1 < r) (hh : h ∈ unitInterval)
    (continuous : ContinuousOn v unitInterval) :
    IntervalIntegrable (fun x : ℝ => x ^ r * v x) volume 0 h :=
  restrict_from_unit hh (endpoint_power_substitution (p := 1) hr (by decide) continuous).1

private theorem moment {r h : ℝ} (hr : -1 < r) :
    (∫ x in (0 : ℝ)..h, x ^ r) = h ^ (r + 1) / (r + 1) := by
  rw [integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

private theorem weighted_remainder {r : ℝ} {v q : ℝ → ℝ} {k : ℕ} (hr : -1 < r)
    (v_cont : ContinuousOn v unitInterval) (q_cont : ContinuousOn q unitInterval)
    (expansion : (fun x => v x - q x) =O[𝓝[>] (0 : ℝ)] fun x => x ^ k) :
    (fun h => cutoffMass r v h - cutoffMass r q h) =O[𝓝[>] (0 : ℝ)]
      fun h => h ^ (r + (k : ℝ) + 1) := by
  obtain ⟨C, estimate⟩ := isBigO_iff.mp expansion
  obtain ⟨u, u_pos, local_estimate⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp estimate
  have rplus : -1 < r + (k : ℝ) := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  apply isBigO_iff.mpr
  refine ⟨|C| / (r + (k : ℝ) + 1), ?_⟩
  have small : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h ∈ Ioo (0 : ℝ) (min 1 u) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨_, mem_Ioi.mpr (lt_min zero_lt_one (mem_Ioi.mp u_pos)), subset_rfl⟩
  filter_upwards [small] with h hh
  have h_unit : h ∈ unitInterval := ⟨hh.1.le, (hh.2.trans_le (min_le_left _ _)).le⟩
  rw [cutoffMass, cutoffMass, ← integral_sub (weighted_integrable hr h_unit v_cont)
    (weighted_integrable hr h_unit q_cont)]
  have integral_bound : IntervalIntegrable (fun x => |C| * x ^ (r + (k : ℝ))) volume 0 h :=
    (intervalIntegrable_rpow' rplus).const_mul _
  have pointwise (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) h) :
      ‖x ^ r * v x - x ^ r * q x‖ ≤ |C| * x ^ (r + (k : ℝ)) := by
    have hx' : x ∈ Ioo (0 : ℝ) u := ⟨hx.1, hx.2.trans_lt (hh.2.trans_le (min_le_right _ _))⟩
    have hb : ‖v x - q x‖ ≤ C * ‖x ^ k‖ := local_estimate hx'
    have x_norm : ‖x ^ k‖ = x ^ k := Real.norm_of_nonneg (pow_nonneg hx.1.le _)
    have p_norm : ‖x ^ r‖ = x ^ r := Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)
    rw [← mul_sub, norm_mul, p_norm, Real.rpow_add hx.1, Real.rpow_natCast, ← x_norm]
    calc
      _ ≤ x ^ r * (C * ‖x ^ k‖) := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx.1.le _)
      _ ≤ x ^ r * (|C| * ‖x ^ k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
          (Real.rpow_nonneg hx.1.le _)
      _ = _ := by ring
  calc
    _ ≤ ∫ x in (0 : ℝ)..h, |C| * x ^ (r + (k : ℝ)) :=
      intervalIntegral.norm_integral_le_of_norm_le hh.1.le (Eventually.of_forall pointwise) integral_bound
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, moment rplus, Real.norm_of_nonneg (Real.rpow_nonneg hh.1.le _)]
      ring

private theorem affine_moment {r : ℝ} (hr : -1 < r) (a b h : ℝ) (hh : 0 ≤ h) :
    cutoffMass r (fun x => a + b * x) h =
      a / (r + 1) * h ^ (r + 1) + b / (r + 2) * h ^ (r + 2) := by
  have sr : -1 < r + 1 := by linarith
  have first : IntervalIntegrable (fun x : ℝ => a * x ^ r) volume 0 h :=
    (intervalIntegrable_rpow' hr).const_mul _
  have second : IntervalIntegrable (fun x : ℝ => b * x ^ (r + 1)) volume 0 h :=
    (intervalIntegrable_rpow' sr).const_mul _
  unfold cutoffMass
  calc
    _ = ∫ x in (0 : ℝ)..h, a * x ^ r + b * x ^ (r + 1) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with x hx
      rw [uIoc_of_le hh] at hx
      rw [Real.rpow_add hx.1, Real.rpow_one]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add first second, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, moment hr, moment sr, show r + 1 + 1 = r + 2 by ring]
      ring

private theorem divide_power_bigO {a b : ℝ} {f : ℝ → ℝ}
    (estimate : f =O[𝓝[>] (0 : ℝ)] fun x => x ^ a) :
    (fun x => f x / x ^ b) =O[𝓝[>] (0 : ℝ)] fun x => x ^ (a - b) := by
  obtain ⟨C, bound⟩ := isBigO_iff.mp estimate
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [bound, eventually_mem_nhdsWithin] with x hx hpos
  have pos : 0 < x := hpos
  rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg pos.le b),
    Real.norm_of_nonneg (Real.rpow_nonneg pos.le (a - b)),
    Real.rpow_sub pos, ← mul_div_assoc]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg pos.le a)] at hx
  exact div_le_div_of_nonneg_right hx (Real.rpow_nonneg pos.le b)

private theorem rpow_right_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => x ^ β) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have continuous := (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).continuousWithinAt (s := Ioi 0)
  simpa only [ContinuousWithinAt, Real.zero_rpow hβ.ne'] using continuous

/-- Math Workspace anchor: h-2799a4796d622084
The lost mass has the source coefficient and an error of order `h^(α+2)`. -/
theorem cutoff_first_order {r : ℝ} {v : ℝ → ℝ} (hr : -1 < r) (continuous : ContinuousOn v unitInterval)
    (expansion : (fun x => v x - v 0) =O[𝓝[>] (0 : ℝ)] fun x => x) :
    (fun h => cutoffMass r v h - v 0 / (r + 1) * h ^ (r + 1)) =O[𝓝[>] (0 : ℝ)]
      fun h => h ^ (r + 2) := by
  have base := weighted_remainder (k := 1) (q := fun _ => v 0) hr continuous continuousOn_const
    (by simpa only [pow_one] using expansion)
  refine (base.congr' ?_ (Eventually.of_forall fun h => by simp only [Nat.cast_one]; congr 1; ring))
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  have pos : 0 < h := hh
  have constant := affine_moment hr (v 0) 0 h pos.le
  simp only [zero_mul, zero_div, add_zero] at constant
  rw [constant]

/-- Math Workspace anchor: h-2799a4796d622084
The leading coefficient is recovered by normalization by the predicted power. -/
theorem cutoff_first_order_limit {r : ℝ} {v : ℝ → ℝ} (hr : -1 < r) (continuous : ContinuousOn v unitInterval)
    (expansion : (fun x => v x - v 0) =O[𝓝[>] (0 : ℝ)] fun x => x) :
    Tendsto (fun h => cutoffMass r v h / h ^ (r + 1)) (𝓝[>] (0 : ℝ)) (𝓝 (v 0 / (r + 1))) := by
  have rem := divide_power_bigO (b := r + 1) (cutoff_first_order hr continuous expansion)
  rw [show r + 2 - (r + 1) = 1 by ring] at rem
  have small := rem.trans_tendsto (rpow_right_zero (by norm_num : (0 : ℝ) < 1))
  have added := (tendsto_const_nhds (x := v 0 / (r + 1))).add small
  rw [add_zero] at added
  apply added.congr'
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  have pos : 0 < h := hh
  have power := (Real.rpow_pos_of_pos pos (r + 1)).ne'
  field_simp
  ring

/-- Math Workspace anchor: h-2799a4796d622084
An exact retained integral leaves precisely the omitted mass as signed error. -/
theorem cutoff_exact_rest {r h : ℝ} {v : ℝ → ℝ} (hr : -1 < r)
    (continuous : ContinuousOn v unitInterval) (hh : h ∈ unitInterval) :
    cutoffMass r v 1 - (∫ x in h..1, x ^ r * v x) = cutoffMass r v h := by
  have intact := weighted_integrable hr (show (1 : ℝ) ∈ unitInterval by norm_num) continuous
  have tail : IntervalIntegrable (fun x : ℝ => x ^ r * v x) volume h 1 := by
    apply intact.mono_set'
    rw [uIoc_of_le hh.2, uIoc_of_le zero_le_one]
    exact Ioc_subset_Ioc_left hh.1
  unfold cutoffMass
  rw [← integral_add_adjacent_intervals (weighted_integrable hr hh continuous) tail]
  ring

/-- Math Workspace anchor: h-04fe7975f27af6b6
The two-term expansion of the exact deleted mass includes the stated `h^(7/3)` remainder. -/
theorem exercise_cutoff_expansion {v : ℝ → ℝ} (continuous : ContinuousOn v unitInterval)
    (expansion : (fun x => v x - (2 - 3 * x)) =O[𝓝[>] (0 : ℝ)] fun x => x ^ 2) :
    (fun h => cutoffMass (-2 / 3) v h - (6 * h ^ (1 / 3 : ℝ) - 9 / 4 * h ^ (4 / 3 : ℝ)))
      =O[𝓝[>] (0 : ℝ)] fun h => h ^ (7 / 3 : ℝ) := by
  have model : ContinuousOn (fun x : ℝ => 2 - 3 * x) unitInterval := by fun_prop
  have estimate := weighted_remainder (k := 2) (r := -2 / 3) (by norm_num) continuous model expansion
  refine estimate.congr' ?_ (Eventually.of_forall fun x => by norm_num)
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  have pos : 0 < h := hh
  have exact_model := affine_moment (by norm_num : (-1 : ℝ) < -2 / 3) 2 (-3) h pos.le
  have eq_model : (fun x : ℝ => 2 + -3 * x) = fun x => 2 - 3 * x := by
    funext x
    ring
  rw [eq_model] at exact_model
  rw [exact_model]
  norm_num
  ring

private theorem exercise_normalized_limit {v : ℝ → ℝ} (continuous : ContinuousOn v unitInterval)
    (expansion : (fun x => v x - (2 - 3 * x)) =O[𝓝[>] (0 : ℝ)] fun x => x ^ 2) :
    Tendsto (fun h => cutoffMass (-2 / 3) v h / h ^ (1 / 3 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 6) := by
  have small := divide_power_bigO (b := 1 / 3) (exercise_cutoff_expansion continuous expansion)
  rw [show (7 / 3 - 1 / 3 : ℝ) = 2 by norm_num] at small
  have zero_rem := small.trans_tendsto (rpow_right_zero (by norm_num : (0 : ℝ) < 2))
  have second : Tendsto (fun h : ℝ => (9 / 4 : ℝ) * h) (𝓝[>] (0 : ℝ)) (𝓝 ((9 / 4 : ℝ) * 0)) :=
    (tendsto_const_nhds (x := (9 / 4 : ℝ))).mul
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)))
  have total := ((tendsto_const_nhds (x := (6 : ℝ))).sub second).add zero_rem
  simp only [mul_zero, sub_zero, add_zero] at total
  apply total.congr'
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  have pos : 0 < h := hh
  have term : h ^ (4 / 3 : ℝ) = h ^ (1 / 3 : ℝ) * h := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add pos, Real.rpow_one]
  rw [term]
  have nonzero := (Real.rpow_pos_of_pos pos (1 / 3)).ne'
  field_simp
  ring

/-- Math Workspace anchor: h-ac6bcaa5859cf4cd
With the remainder of the interval integrated exactly, error divided by the cut size diverges. -/
theorem exercise_cutoff_diverges {v : ℝ → ℝ} (continuous : ContinuousOn v unitInterval)
    (expansion : (fun x => v x - (2 - 3 * x)) =O[𝓝[>] (0 : ℝ)] fun x => x ^ 2) :
    Tendsto (fun h => cutoffMass (-2 / 3) v h / h) (𝓝[>] (0 : ℝ)) atTop := by
  have dominant := (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-2 / 3 : ℝ) < 0)).atTop_mul_const
    (by norm_num : (0 : ℝ) < 3)
  apply tendsto_atTop_mono' _ ?_ dominant
  have positive_band := (exercise_normalized_limit continuous expansion).eventually
    (Ioi_mem_nhds (by norm_num : (3 : ℝ) < 6))
  filter_upwards [positive_band, eventually_mem_nhdsWithin] with h hb hh
  have pos : 0 < h := hh
  have hb' : 3 ≤ cutoffMass (-2 / 3) v h / h ^ (1 / 3 : ℝ) := hb.le
  have power_identity : h ^ (-2 / 3 : ℝ) = h ^ (1 / 3 : ℝ) / h := by
    rw [show (-2 / 3 : ℝ) = 1 / 3 - 1 by norm_num, Real.rpow_sub pos, Real.rpow_one]
  calc
    h ^ (-2 / 3 : ℝ) * 3 ≤ (cutoffMass (-2 / 3) v h / h ^ (1 / 3 : ℝ)) * h ^ (-2 / 3 : ℝ) := by
      rw [mul_comm (h ^ (-2 / 3 : ℝ)) (3 : ℝ)]
      exact mul_le_mul_of_nonneg_right hb' (Real.rpow_nonneg pos.le _)
    _ = _ := by
      rw [power_identity]
      field_simp [(Real.rpow_pos_of_pos pos (1 / 3)).ne', pos.ne']

/-- Math Workspace anchor: h-ac6bcaa5859cf4cd
If the retained interval is exact, the signed total error has no `O(h)` bound. -/
theorem exercise_cutoff_not_bigO {v : ℝ → ℝ} (continuous : ContinuousOn v unitInterval)
    (expansion : (fun x => v x - (2 - 3 * x)) =O[𝓝[>] (0 : ℝ)] fun x => x ^ 2) :
    ¬ (cutoffMass (-2 / 3) v =O[𝓝[>] (0 : ℝ)] fun h => h) := by
  intro order
  obtain ⟨C, bound⟩ := isBigO_iff.mp order
  have large := (exercise_cutoff_diverges continuous expansion).eventually_gt_atTop C
  have impossible : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [large, bound, eventually_mem_nhdsWithin] with h hlarge hbound hh
    have pos : 0 < h := hh
    have hb : cutoffMass (-2 / 3) v h ≤ C * ‖h‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hbound)
    rw [Real.norm_of_nonneg pos.le] at hb
    exact (not_lt_of_ge ((div_le_iff₀ pos).mpr hb)) hlarge
  obtain ⟨_, contradiction⟩ := impossible.exists
  exact contradiction

end
end MathLibrary.NumericalAnalysis.Quadrature.Endpoint
