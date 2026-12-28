import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace MathLibrary.Analysis

open Filter Set
open scoped Topology

/-- The basic oscillatory kernel `x² sin (1/x)`, with value zero at the origin. -/
noncomputable def oscillatoryKernel (x : ℝ) : ℝ := x ^ 2 * Real.sin x⁻¹

@[simp] theorem oscillatoryKernel_zero : oscillatoryKernel 0 = 0 := by simp [oscillatoryKernel]

/-- Math Workspace anchor: h-580093df6b99fd7b
-/
theorem hasDerivAt_oscillatoryKernel_zero : HasDerivAt oscillatoryKernel 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hAbs : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero] using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
  have hZero : Tendsto (fun t : ℝ => t * Real.sin t⁻¹) (𝓝 0) (𝓝 0) := by
    apply squeeze_zero_norm _ hAbs
    intro t
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  apply (hZero.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [zero_add, smul_eq_mul]
  rw [oscillatoryKernel_zero, sub_zero, oscillatoryKernel]
  field_simp

theorem hasDerivAt_oscillatoryKernel_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt oscillatoryKernel (2 * x * Real.sin x⁻¹ - Real.cos x⁻¹) x := by
  have hi := (Real.hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv hx)
  have hp := ((hasDerivAt_id x).pow 2).mul hi
  convert hp using 1
  simp
  field_simp
  ring

theorem differentiable_oscillatoryKernel : Differentiable ℝ oscillatoryKernel := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact hasDerivAt_oscillatoryKernel_zero.differentiableAt
  · exact (hasDerivAt_oscillatoryKernel_of_ne_zero hx).differentiableAt

/-- Away from zero, the ordinary derivative is continuous. -/
theorem continuousOn_deriv_oscillatoryKernel_positive : ContinuousOn (deriv oscillatoryKernel) (Ioi 0) := by
  have hInv : ContinuousOn (fun x : ℝ => x⁻¹) (Ioi 0) :=
    continuous_id.continuousOn.inv₀ (fun x hx => show x ≠ 0 from (show (0 : ℝ) < x from hx).ne')
  have hForm : ContinuousOn (fun x : ℝ => 2 * x * Real.sin x⁻¹ - Real.cos x⁻¹) (Ioi 0) :=
    ((continuous_const.mul continuous_id).continuousOn.mul (Real.continuous_sin.comp_continuousOn hInv)).sub
      (Real.continuous_cos.comp_continuousOn hInv)
  exact hForm.congr fun x hx => (hasDerivAt_oscillatoryKernel_of_ne_zero hx.ne').deriv

noncomputable def oddOscillationNode (n : ℕ) : ℝ := (((2 * n + 1 : ℕ) : ℝ) * Real.pi)⁻¹

noncomputable def evenOscillationNode (n : ℕ) : ℝ := (((2 * (n + 1) : ℕ) : ℝ) * Real.pi)⁻¹

theorem oddOscillationNode_pos (n : ℕ) : 0 < oddOscillationNode n := by
  unfold oddOscillationNode
  positivity

theorem evenOscillationNode_pos (n : ℕ) : 0 < evenOscillationNode n := by
  unfold evenOscillationNode
  positivity

private theorem tendsto_inverse_nat_pi_atTop {k : ℕ → ℕ} (hk : ∀ n, n ≤ k n) :
    Tendsto (fun n => ((k n : ℝ) * Real.pi)⁻¹) atTop (𝓝 0) := by
  have hTop : Tendsto (fun n => (k n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast hk n) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp (hTop.atTop_mul_const Real.pi_pos)

/-- Math Workspace anchor: h-580093df6b99fd7b
-/
theorem tendsto_oddOscillationNode_zero : Tendsto oddOscillationNode atTop (𝓝 0) :=
  tendsto_inverse_nat_pi_atTop (k := fun n => 2 * n + 1) (by intro n; change n ≤ 2 * n + 1; omega)

/-- Math Workspace anchor: h-580093df6b99fd7b
-/
theorem tendsto_evenOscillationNode_zero : Tendsto evenOscillationNode atTop (𝓝 0) :=
  tendsto_inverse_nat_pi_atTop (k := fun n => 2 * (n + 1)) (by intro n; change n ≤ 2 * (n + 1); omega)

/-- Math Workspace anchor: h-580093df6b99fd7b
-/
theorem deriv_oscillatoryKernel_oddNode (n : ℕ) : deriv oscillatoryKernel (oddOscillationNode n) = 1 := by
  rw [(hasDerivAt_oscillatoryKernel_of_ne_zero (oddOscillationNode_pos n).ne').deriv]
  unfold oddOscillationNode
  rw [inv_inv, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  norm_num [pow_add, pow_mul]

/-- Math Workspace anchor: h-580093df6b99fd7b
-/
theorem deriv_oscillatoryKernel_evenNode (n : ℕ) : deriv oscillatoryKernel (evenOscillationNode n) = -1 := by
  rw [(hasDerivAt_oscillatoryKernel_of_ne_zero (evenOscillationNode_pos n).ne').deriv]
  unfold evenOscillationNode
  rw [inv_inv, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  norm_num [pow_mul]

/-- Each paired positive interval already contains the complete derivative value range
between the two limiting oscillation values.

Math Workspace anchor: h-580093df6b99fd7b
-/
theorem oscillatoryKernel_derivative_intermediate_on_nodes (n : ℕ) :
    Icc (-1 : ℝ) 1 ⊆ deriv oscillatoryKernel '' Icc (evenOscillationNode n) (oddOscillationNode n) := by
  have hOrd : evenOscillationNode n ≤ oddOscillationNode n := by
    unfold evenOscillationNode oddOscillationNode
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
    exact_mod_cast (show 2 * n + 1 ≤ 2 * (n + 1) by omega)
  have hSub : Icc (evenOscillationNode n) (oddOscillationNode n) ⊆ Ioi 0 :=
    fun _ hx => (evenOscillationNode_pos n).trans_le hx.1
  have hRange := intermediate_value_Icc hOrd (continuousOn_deriv_oscillatoryKernel_positive.mono hSub)
  rw [deriv_oscillatoryKernel_evenNode, deriv_oscillatoryKernel_oddNode] at hRange
  exact hRange

end MathLibrary.Analysis
