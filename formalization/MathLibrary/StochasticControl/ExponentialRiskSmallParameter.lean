import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Variance

/-! Uniform expansion of the entropic certainty equivalent for bounded random costs. -/

open MeasureTheory ProbabilityTheory

namespace MathLibrary.StochasticControl.ExponentialRisk

noncomputable section

private theorem abs_exp_sub_quadratic {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ 3 * |x| ^ 3 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 3
  have he : Complex.exp (x : ℂ) - (∑ i ∈ Finset.range 3, (x : ℂ) ^ i / i.factorial) =
      ((Real.exp x - (1 + x + x ^ 2 / 2) : ℝ) : ℂ) := by
    push_cast
    norm_num [Finset.sum_range_succ, Complex.ofReal_exp]
  rw [he, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have h₁ := (Real.exp_le_exp.mpr hx).trans Real.exp_one_lt_three.le
  exact h.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left h₁ (pow_nonneg (abs_nonneg x) 3))

private theorem abs_log_sub_quadratic {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u + u ^ 2 / 2| ≤ 2 * |u| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u)
    (by rw [abs_neg]; linarith only [hu]) 2
  have hl : (∑ i ∈ Finset.range 2, (-u) ^ (i + 1) / (↑i + 1)) + Real.log (1 - -u) =
      Real.log (1 + u) - u + u ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ]
    ring
  rw [hl, abs_neg] at h
  change |Real.log (1 + u) - u + u ^ 2 / 2| ≤ |u| ^ 3 / (1 - |u|) at h
  apply h.trans
  apply (div_le_iff₀ (by linarith only [hu] : 0 < 1 - |u|)).mpr
  have hfactor : 1 ≤ 2 * (1 - |u|) := by linarith only [hu]
  calc
    |u| ^ 3 = |u| ^ 3 * 1 := (mul_one _).symm
    _ ≤ |u| ^ 3 * (2 * (1 - |u|)) :=
      mul_le_mul_of_nonneg_left hfactor (pow_nonneg (abs_nonneg u) 3)
    _ = _ := by ring

private theorem log_moment_error {t a b u : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 4)
    (ha : |a| ≤ t) (hb : |b| ≤ t ^ 2 / 2) (h : |u - a - b| ≤ 3 * t ^ 3) :
    |Real.log (1 + u) - (a + b - a ^ 2 / 2)| ≤ 24 * t ^ 3 := by
  have ht₂ := sq_nonneg t
  have ht₃ : 0 ≤ t ^ 3 := pow_nonneg ht₀ _
  have hab : |u - a| ≤ 2 * t ^ 2 := by
    have htri := (abs_add_le (u - a - b) b).trans (add_le_add h hb)
    rw [sub_add_cancel] at htri
    nlinarith only [htri, mul_le_mul_of_nonneg_right ht ht₂, ht₂]
  have hu : |u| ≤ 2 * t := by
    have htri := (abs_add_le (u - a) a).trans (add_le_add hab ha)
    rw [sub_add_cancel] at htri
    nlinarith only [htri, mul_le_mul_of_nonneg_right ht ht₀, ht₀]
  have hua : |u + a| ≤ 3 * t := by linarith only [(abs_add_le u a).trans (add_le_add hu ha)]
  have hdiff : |u ^ 2 - a ^ 2| ≤ 6 * t ^ 3 := by
    rw [show u ^ 2 - a ^ 2 = (u - a) * (u + a) by ring, abs_mul]
    nlinarith only [mul_le_mul hab hua (abs_nonneg _) (by positivity : 0 ≤ 2 * t ^ 2)]
  have hlog := abs_log_sub_quadratic (hu.trans (by linarith only [ht]))
  have hl : |Real.log (1 + u) - u + u ^ 2 / 2| ≤ 16 * t ^ 3 := by
    have hc := pow_le_pow_left₀ (abs_nonneg u) hu 3
    nlinarith only [hlog, hc]
  have hhalf : |(u ^ 2 - a ^ 2) / 2| ≤ 3 * t ^ 3 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hdiff]
  rw [show Real.log (1 + u) - (a + b - a ^ 2 / 2) =
    (Real.log (1 + u) - u + u ^ 2 / 2) + (u - a - b) - (u ^ 2 - a ^ 2) / 2 by ring]
  have hh := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hl h)) hhalf)
  linarith only [hh, ht₃]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem abs_integral_le_bound (f : Ω → ℝ) {C : ℝ} (h : ∀ᵐ ω ∂μ, |f ω| ≤ C) :
    |∫ ω, f ω ∂μ| ≤ C := by
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
      (by simpa only [Real.norm_eq_abs] using h)

theorem variance_le_bound_sq (X : Ω → ℝ) (hX : AEMeasurable X μ) {B : ℝ}
    (hbound : ∀ᵐ ω ∂μ, |X ω| ≤ B) : variance X μ ≤ B ^ 2 := by
  have hLp : MemLp X 2 μ := .of_bound hX.aestronglyMeasurable B (by simpa only [Real.norm_eq_abs])
  have hsecond := abs_integral_le_bound (μ := μ) (fun ω => X ω ^ 2) (C := B ^ 2) (by
    filter_upwards [hbound] with ω hω
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  rw [variance_eq_sub hLp]
  change (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 ≤ _
  linarith only [le_abs_self (∫ ω, X ω ^ 2 ∂μ), hsecond, sq_nonneg (∫ ω, X ω ∂μ)]

/-- Math Workspace anchor: h-1f86843b277c804f

A law-independent quadratic error bound for bounded random costs on any probability space. -/
theorem bounded_certaintyEquivalent_expansion (X : Ω → ℝ) (hX : AEMeasurable X μ)
    {B θ : ℝ} (hB : 0 ≤ B) (hbound : ∀ᵐ ω ∂μ, |X ω| ≤ B)
    (hθ : 0 < θ) (ht : θ * B ≤ 1 / 4) :
    |Real.log (∫ ω, Real.exp (θ * X ω) ∂μ) / θ - (∫ ω, X ω ∂μ) - θ / 2 * variance X μ| ≤
      24 * B ^ 3 * θ ^ 2 := by
  let moment := ∫ ω, Real.exp (θ * X ω) ∂μ
  let first := ∫ ω, X ω ∂μ
  let second := ∫ ω, X ω ^ 2 ∂μ
  let t := θ * B
  let a := θ * first
  let b := θ ^ 2 / 2 * second
  let u := moment - 1
  have ht₀ : 0 ≤ t := mul_nonneg hθ.le hB
  have hi : Integrable X μ := .of_bound hX.aestronglyMeasurable B (by simpa only [Real.norm_eq_abs])
  have hi₂ : Integrable (fun ω => X ω ^ 2) μ :=
    .of_bound (hX.pow_const 2).aestronglyMeasurable (B ^ 2) (by
      filter_upwards [hbound] with ω hω
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have hie : Integrable (fun ω => Real.exp (θ * X ω)) μ := by
    apply Integrable.of_bound
      (Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul hX)).aestronglyMeasurable
      (Real.exp t)
    filter_upwards [hbound] with ω hω
    change ‖Real.exp (θ * X ω)‖ ≤ Real.exp t
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hθ.le)
  have hfit (s : ℝ) (hs : |s| ≤ B) : |θ * s| ≤ t := by
    rw [abs_mul, abs_of_pos hθ]
    exact mul_le_mul_of_nonneg_left hs hθ.le
  have ha : |a| ≤ t := hfit _ (abs_integral_le_bound X hbound)
  have hs : |second| ≤ B ^ 2 := by
    apply abs_integral_le_bound
    filter_upwards [hbound] with ω hω
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hb : |b| ≤ t ^ 2 / 2 := by
    dsimp only [b, t]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ ^ 2 / 2), mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ θ ^ 2 / 2)]
  have hpoly : Integrable (fun ω => (1 : ℝ) + θ * X ω + (θ ^ 2 / 2) * X ω ^ 2) μ :=
    ((integrable_const _).add (hi.const_mul _)).add (hi₂.const_mul _)
  have hInt : (∫ ω, (1 : ℝ) + θ * X ω + (θ ^ 2 / 2) * X ω ^ 2 ∂μ) = 1 + a + b := by
    calc
      _ = (∫ ω, (1 : ℝ) + θ * X ω ∂μ) + ∫ ω, (θ ^ 2 / 2) * X ω ^ 2 ∂μ :=
        integral_add ((integrable_const _).add (hi.const_mul _)) (hi₂.const_mul _)
      _ = _ := by
        rw [show (∫ ω, (1 : ℝ) + θ * X ω ∂μ) =
          (∫ _ : Ω, (1 : ℝ) ∂μ) + ∫ ω, θ * X ω ∂μ from integral_add (integrable_const _) (hi.const_mul _)]
        simp only [integral_const_mul, integral_const, probReal_univ, one_smul, a, b, first, second]
  have herr : |u - a - b| ≤ 3 * t ^ 3 := by
    have heq (ω : Ω) :
        1 + θ * X ω + (θ ^ 2 / 2) * X ω ^ 2 = 1 + θ * X ω + (θ * X ω) ^ 2 / 2 := by ring
    have hin := abs_integral_le_bound (μ := μ)
      (fun ω => Real.exp (θ * X ω) - (1 + θ * X ω + (θ ^ 2 / 2) * X ω ^ 2))
      (C := 3 * t ^ 3) (by
        filter_upwards [hbound] with ω hω
        have hsmall := hfit _ hω
        rw [heq]
        exact (abs_exp_sub_quadratic (hsmall.trans (by linarith only [ht]))).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hsmall 3) (by norm_num)))
    rw [integral_sub hie hpoly, hInt] at hin
    rw [show u - a - b = moment - (1 + a + b) by dsimp only [u]; ring]
    exact hin
  have hlog := log_moment_error ht₀ ht ha hb herr
  have hLp : MemLp X 2 μ := .of_bound hX.aestronglyMeasurable B (by simpa only [Real.norm_eq_abs])
  rw [variance_eq_sub hLp]
  change |Real.log moment / θ - first - θ / 2 * (second - first ^ 2)| ≤ _
  have hrewrite : Real.log moment / θ - first - θ / 2 * (second - first ^ 2) =
      (Real.log (1 + u) - (a + b - a ^ 2 / 2)) / θ := by
    dsimp only [u, a, b]
    rw [show 1 + (moment - 1) = moment by ring]
    field_simp [hθ.ne']
    ring
  rw [hrewrite, abs_div, abs_of_pos hθ]
  apply (div_le_iff₀ hθ).mpr
  exact hlog.trans_eq (by dsimp only [t]; ring)

end

end MathLibrary.StochasticControl.ExponentialRisk
