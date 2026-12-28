import MathLibrary.Analysis.DarbouxOscillation.OscillatoryDerivative
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- The kernel's norm is at most one on the unit interval about zero. -/
theorem norm_oscillatoryKernel_le_one {t : ℝ} (ht : |t| ≤ 1) : ‖oscillatoryKernel t‖ ≤ 1 := by
  rw [oscillatoryKernel, Real.norm_eq_abs, abs_mul, abs_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_sin_le_one _)).trans
    (pow_le_one₀ (abs_nonneg _) ht)

/-- The actual ordinary derivative is bounded in norm by three, including at zero. -/
theorem norm_deriv_oscillatoryKernel_le_three {t : ℝ} (ht : |t| ≤ 1) :
    ‖deriv oscillatoryKernel t‖ ≤ 3 := by
  rcases eq_or_ne t 0 with rfl | hne
  · rw [hasDerivAt_oscillatoryKernel_zero.deriv, norm_zero]
    norm_num
  · rw [(hasDerivAt_oscillatoryKernel_of_ne_zero hne).deriv, Real.norm_eq_abs]
    have hSin : |2 * t * Real.sin t⁻¹| ≤ 2 * |t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (abs_nonneg _)) (Real.abs_sin_le_one _)
    calc
      |2 * t * Real.sin t⁻¹ - Real.cos t⁻¹| ≤ |2 * t * Real.sin t⁻¹| + |Real.cos t⁻¹| :=
        abs_sub _ _
      _ ≤ 2 * |t| + 1 := add_le_add hSin (Real.abs_cos_le_one _)
      _ ≤ 3 := by linarith

/-- Bounds on the shifted kernel term and its derivative are uniform over the closed
unit interval, with the coefficient's absolute value as the summable factor. -/
theorem oscillatoryShift_term_bounds {a c x : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖c * oscillatoryKernel (x - a)‖ ≤ |c| ∧ ‖c * deriv oscillatoryKernel (x - a)‖ ≤ 3 * |c| := by
  have hSub : |x - a| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hx.1, hx.2]
  constructor
  · rw [norm_mul, Real.norm_eq_abs c]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_oscillatoryKernel_le_one hSub)
  · rw [norm_mul, Real.norm_eq_abs c, mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (norm_deriv_oscillatoryKernel_le_three hSub) (abs_nonneg _)

/-- Both the shifted kernel terms and the derivative terms are absolutely summable
at each point of the closed unit interval. -/
theorem oscillatorySeries_summable_norms {a c : ℕ → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (hc : Summable fun j => |c j|)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (Summable fun j => ‖c j * oscillatoryKernel (x - a j)‖) ∧
      Summable fun j => ‖c j * deriv oscillatoryKernel (x - a j)‖ :=
  ⟨.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (oscillatoryShift_term_bounds (ha j) hx).1) hc,
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (oscillatoryShift_term_bounds (ha j) hx).2)
      (hc.mul_left 3)⟩

/-- The kernel series and the series of its ordinary derivatives converge uniformly
on the closed unit interval. -/
theorem oscillatorySeries_uniformConvergence {a c : ℕ → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (hc : Summable fun j => |c j|) :
    TendstoUniformlyOn (fun N x => ∑ j ∈ Finset.range N, c j * oscillatoryKernel (x - a j))
      (fun x => ∑' j, c j * oscillatoryKernel (x - a j)) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun N x => ∑ j ∈ Finset.range N, c j * deriv oscillatoryKernel (x - a j))
      (fun x => ∑' j, c j * deriv oscillatoryKernel (x - a j)) atTop (Icc 0 1) :=
  ⟨tendstoUniformlyOn_tsum_nat hc (fun j _ hx => (oscillatoryShift_term_bounds (ha j) hx).1),
    tendstoUniformlyOn_tsum_nat (hc.mul_left 3) (fun j _ hx => (oscillatoryShift_term_bounds (ha j) hx).2)⟩

/-- The actual pointwise sum is continuous on the whole closed unit interval. -/
theorem continuousOn_oscillatorySeries {a c : ℕ → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (hc : Summable fun j => |c j|) :
    ContinuousOn (fun x => ∑' j, c j * oscillatoryKernel (x - a j)) (Icc 0 1) := by
  apply continuousOn_tsum _ hc (fun j _ hx => (oscillatoryShift_term_bounds (ha j) hx).1)
  intro j
  exact (((differentiable_oscillatoryKernel.continuous).comp
    (continuous_id.sub continuous_const)).const_mul (c j)).continuousOn

private theorem hasDerivAt_oscillatoryShift (a c x : ℝ) :
    HasDerivAt (fun y => c * oscillatoryKernel (y - a)) (c * deriv oscillatoryKernel (x - a)) x := by
  have h := (differentiable_oscillatoryKernel (x - a)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const a)
  simpa only [Function.comp_apply, id_eq, mul_one] using h.const_mul c

/-- On the open unit interval the actual derivative of the kernel sum is the
sum of the actual derivatives. The derivative terms need only a uniform summable bound. -/
theorem hasDerivAt_oscillatorySeries {a c : ℕ → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (hc : Summable fun j => |c j|)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => ∑' j, c j * oscillatoryKernel (y - a j))
      (∑' j, c j * deriv oscillatoryKernel (x - a j)) x := by
  have hMid : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  exact hasDerivAt_tsum_of_isPreconnected (hc.mul_left 3) isOpen_Ioo (convex_Ioo 0 1).isPreconnected
    (fun j y _ => hasDerivAt_oscillatoryShift (a j) (c j) y)
    (fun j _ hy => (oscillatoryShift_term_bounds (ha j) (Ioo_subset_Icc_self hy)).2)
    hMid (oscillatorySeries_summable_norms ha hc (Ioo_subset_Icc_self hMid)).1.of_norm hx

/-- The entire sum of derivative terms has the uniform norm bound three times
 the sum of the coefficient magnitudes. -/
theorem norm_oscillatorySeries_deriv_terms_le {a c : ℕ → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (hc : Summable fun j => |c j|)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖∑' j, c j * deriv oscillatoryKernel (x - a j)‖ ≤ 3 * ∑' j, |c j| := by
  simpa only [tsum_mul_left] using
    (tsum_of_norm_bounded (hc.mul_left 3).hasSum fun j => (oscillatoryShift_term_bounds (ha j) hx).2)

end MathLibrary.Analysis
