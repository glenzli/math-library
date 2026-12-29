import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic

/-! # Line and parabola limits for the difference quotient in Exercise 1.5 -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Set
open scoped Topology

/-- The function in Exercise 1.5. The formula also gives zero at the origin. -/
noncomputable def curvedDifferenceExample (z : ℂ) : ℂ :=
  z * (↑(z.re ^ 2 * z.im / (z.re ^ 4 + z.im ^ 2)) : ℂ)

@[simp] theorem curvedDifferenceExample_zero : curvedDifferenceExample 0 = 0 := by
  simp [curvedDifferenceExample]

/-- Math Workspace anchor: h-0f073217807e1d41
The bound used in the answer holds on the entire plane. -/
theorem norm_curvedDifferenceExample_le (z : ℂ) : ‖curvedDifferenceExample z‖ ≤ ‖z‖ / 2 := by
  have hnum : 2 * |z.re ^ 2 * z.im| ≤ z.re ^ 4 + z.im ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg z.re)]
    nlinarith [sq_nonneg (z.re ^ 2 - |z.im|), sq_abs z.im]
  have hden : 0 ≤ z.re ^ 4 + z.im ^ 2 := by positivity
  have hratio : |z.re ^ 2 * z.im / (z.re ^ 4 + z.im ^ 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_nonneg hden]
    rcases eq_or_lt_of_le hden with hzero | hpos
    · rw [← hzero, div_zero]
      norm_num
    · apply (div_le_iff₀ hpos).2
      linarith
  calc
    ‖curvedDifferenceExample z‖ = ‖z‖ * |z.re ^ 2 * z.im / (z.re ^ 4 + z.im ^ 2)| := by
      rw [curvedDifferenceExample, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖z‖ * (1 / 2) := mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
    _ = ‖z‖ / 2 := by ring

/-- Math Workspace anchor: h-0f073217807e1d41
The function is continuous at the origin. -/
theorem continuousAt_curvedDifferenceExample : ContinuousAt curvedDifferenceExample 0 := by
  rw [ContinuousAt, curvedDifferenceExample_zero]
  apply squeeze_zero_norm norm_curvedDifferenceExample_le
  simpa only [norm_zero, zero_div] using
    ((continuous_norm.div_const 2).continuousAt (x := (0 : ℂ))).tendsto

private theorem curvedDifferenceExample_quotient {z : ℂ} (hz : z ≠ 0) :
    curvedDifferenceExample z / z = (↑(z.re ^ 2 * z.im / (z.re ^ 4 + z.im ^ 2)) : ℂ) := by
  rw [curvedDifferenceExample, mul_comm, mul_div_cancel_right₀ _ hz]

/-- Math Workspace anchor: h-0f073217807e1d41
Every real line through zero in a nonzero complex direction gives limit zero. -/
theorem tendsto_curvedDifferenceExample_quotient_line (a b : ℝ) (hab : ¬ (a = 0 ∧ b = 0)) :
    Tendsto (fun t : ℝ =>
      curvedDifferenceExample ((t : ℂ) * (⟨a, b⟩ : ℂ)) / ((t : ℂ) * (⟨a, b⟩ : ℂ)))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  let line (t : ℝ) : ℂ := (t : ℂ) * (⟨a, b⟩ : ℂ)
  have hu : (⟨a, b⟩ : ℂ) ≠ 0 := fun h => hab ⟨congrArg re h, congrArg im h⟩
  have hline {t : ℝ} (ht : t ≠ 0) : line t ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht) hu
  have hre (t : ℝ) : (line t).re = t * a := by simp [line, Complex.mul_re]
  have him (t : ℝ) : (line t).im = t * b := by simp [line, Complex.mul_im]
  change Tendsto (fun t : ℝ => curvedDifferenceExample (line t) / line t) (𝓝[≠] (0 : ℝ)) (𝓝 0)
  by_cases hb : b = 0
  · refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [curvedDifferenceExample_quotient (hline ht), him, hb]
    simp
  · have hnum : ContinuousAt (fun t : ℝ => t * a ^ 2 * b) 0 := by fun_prop
    have hden : ContinuousAt (fun t : ℝ => t ^ 2 * a ^ 4 + b ^ 2) 0 := by fun_prop
    have hden0 : ((0 : ℝ) ^ 2 * a ^ 4 + b ^ 2) ≠ 0 := by
      simpa using pow_ne_zero 2 hb
    have hcont : ContinuousAt (fun t : ℝ => (↑(t * a ^ 2 * b / (t ^ 2 * a ^ 4 + b ^ 2)) : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp (hnum.div hden hden0)
    have hlim : Tendsto (fun t : ℝ => (↑(t * a ^ 2 * b / (t ^ 2 * a ^ 4 + b ^ 2)) : ℂ))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [curvedDifferenceExample_quotient (hline ht), hre, him]
    congr 1
    symm
    calc
      (t * a) ^ 2 * (t * b) / ((t * a) ^ 4 + (t * b) ^ 2) =
          (t ^ 2 * (t * a ^ 2 * b)) / (t ^ 2 * (t ^ 2 * a ^ 4 + b ^ 2)) := by
            congr 1 <;> ring
      _ = t * a ^ 2 * b / (t ^ 2 * a ^ 4 + b ^ 2) := mul_div_mul_left _ _ (pow_ne_zero 2 ht)

/-- The path `t + it²` in Exercise 1.5. -/
noncomputable def parabolicApproach (t : ℝ) : ℂ := (t : ℂ) + (↑(t ^ 2) : ℂ) * I

private theorem parabolicApproach_re (t : ℝ) : (parabolicApproach t).re = t := by
  simp only [parabolicApproach, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private theorem parabolicApproach_im (t : ℝ) : (parabolicApproach t).im = t ^ 2 := by
  simp only [parabolicApproach, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]

/-- Math Workspace anchor: h-0f073217807e1d41
The difference quotient is exactly one half at every nonzero point on the parabolic path. -/
theorem curvedDifferenceExample_quotient_parabola (t : ℝ) (ht : t ≠ 0) :
    curvedDifferenceExample (parabolicApproach t) / parabolicApproach t = 1 / 2 := by
  have hne : parabolicApproach t ≠ 0 := fun h => ht ((parabolicApproach_re t).symm.trans (congrArg re h))
  have hratio : t ^ 2 * t ^ 2 / (t ^ 4 + (t ^ 2) ^ 2) = (1 / 2 : ℝ) := by
    rw [show t ^ 4 + (t ^ 2) ^ 2 = 2 * t ^ 4 by ring]
    field_simp [ht]
  rw [curvedDifferenceExample_quotient hne, parabolicApproach_re, parabolicApproach_im, hratio,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

private theorem tendsto_punctured_complex_of_nonzero {g : ℝ → ℂ} (hg : ContinuousAt g 0)
    (hzero : g 0 = 0) (hne : ∀ t ≠ 0, g t ≠ 0) :
    Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono (fun t ht => hne t ht)⟩
  simpa only [hzero] using hg.tendsto.mono_left nhdsWithin_le_nhds

/-- Math Workspace anchor: h-0f073217807e1d41
The distinct line and parabola limits rule out complex differentiability at zero. -/
theorem not_differentiableAt_curvedDifferenceExample : ¬ DifferentiableAt ℂ curvedDifferenceExample 0 := by
  intro hd
  let L := deriv curvedDifferenceExample 0
  have hquot : Tendsto (fun h : ℂ => curvedDifferenceExample h / h) (𝓝[≠] (0 : ℂ)) (𝓝 L) := by
    simpa only [zero_add, curvedDifferenceExample_zero, sub_zero, smul_eq_mul, div_eq_inv_mul] using
      hd.hasDerivAt.tendsto_slope_zero
  have hx := tendsto_punctured_complex_of_nonzero (g := fun t => (t : ℂ))
    Complex.continuous_ofReal.continuousAt Complex.ofReal_zero (fun _ ht => Complex.ofReal_ne_zero.mpr ht)
  have hline : Tendsto (fun t : ℝ => curvedDifferenceExample (t : ℂ) / (t : ℂ))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa [show (⟨1, 0⟩ : ℂ) = 1 from rfl] using
      tendsto_curvedDifferenceExample_quotient_line 1 0 (by simp)
  have hL0 : L = 0 := tendsto_nhds_unique (hquot.comp hx) hline
  have hcont : ContinuousAt parabolicApproach 0 := by
    unfold parabolicApproach
    fun_prop
  have hp := tendsto_punctured_complex_of_nonzero hcont (by simp [parabolicApproach]) (by
    intro t ht hzero
    exact ht ((parabolicApproach_re t).symm.trans (congrArg re hzero)))
  have hpar : Tendsto (fun t : ℝ => curvedDifferenceExample (parabolicApproach t) / parabolicApproach t)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
    refine (tendsto_const_nhds (x := (1 / 2 : ℂ))).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (curvedDifferenceExample_quotient_parabola t ht).symm
  have hLhalf : L = 1 / 2 := tendsto_nhds_unique (hquot.comp hp) hpar
  exact (one_div_ne_zero (by norm_num : (2 : ℂ) ≠ 0)) (hLhalf.symm.trans hL0)

end MathLibrary.ComplexAnalysis
