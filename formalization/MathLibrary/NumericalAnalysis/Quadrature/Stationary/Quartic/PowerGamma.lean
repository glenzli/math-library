import MathLibrary.NumericalAnalysis.Quadrature.Stationary.Fresnel.Improper
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Laplace-damped fractional powers on the positive half-line -/

open Complex Filter MeasureTheory Set
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.Stationary

noncomputable section

/-- A real power of the positive coordinate with a complex exponential damping parameter. -/
def dampedPower (p : ℝ) (b : ℂ) (x : ℝ) : ℂ :=
  Complex.ofReal (x ^ p) * Complex.exp (-b * (x : ℂ))

theorem dampedPower_measurable (p : ℝ) (b : ℂ) : Measurable (dampedPower p b) := by
  unfold dampedPower
  fun_prop

theorem dampedPower_norm {p x : ℝ} (b : ℂ) (hx : 0 ≤ x) :
    ‖dampedPower p b x‖ = x ^ p * Real.exp (-b.re * x) := by
  rw [dampedPower, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx _), Complex.norm_exp, mul_comm (-b), re_ofReal_mul, neg_re]
  ring

/-- Positive real damping makes the comparison integral absolutely convergent. -/
theorem dampedPower_integrable {p : ℝ} {b : ℂ} (hp : -1 < p) (hb : 0 < b.re) :
    IntegrableOn (dampedPower p b) (Ioi 0) := by
  have dom := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hp le_rfl hb
  apply Integrable.mono' dom (dampedPower_measurable p b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [dampedPower_norm b hx.le, Real.rpow_one]

private theorem laplace_differentiable {p : ℝ} (hp : -1 < p) :
    DifferentiableOn ℂ (fun b => ∫ x in Ioi (0 : ℝ), dampedPower p b x) {b : ℂ | 0 < b.re} := by
  intro b hb
  change 0 < b.re at hb
  obtain ⟨r, hr, hrb⟩ := exists_between hb
  let s : Set ℂ := {z | r < z.re}
  let μ := volume.restrict (Ioi (0 : ℝ))
  let derivative := fun (z : ℂ) (x : ℝ) => -dampedPower (p + 1) z x
  let majorize := fun x : ℝ => x ^ (p + 1) * Real.exp (-r * x)
  have hs : s ∈ 𝓝 b := (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hrb
  have dom : Integrable majorize μ := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p + 1) (b := r) (by linarith) le_rfl hr
  have bound : ∀ᵐ x ∂μ, ∀ z ∈ s, ‖derivative z x‖ ≤ majorize x := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    intro z hz
    change r < z.re at hz
    dsimp only [derivative]
    rw [norm_neg, dampedPower_norm z hx.le]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz.le) hx.le)
  have diff : ∀ᵐ x ∂μ, ∀ z ∈ s, HasDerivAt (fun w => dampedPower p w x) (derivative z x) z := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    intro z _
    have pre : HasDerivAt (fun w : ℂ => -w * (x : ℂ)) (-(x : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (x : ℂ))
    convert pre.cexp.const_mul (Complex.ofReal (x ^ p)) using 1
    dsimp only [derivative]
    rw [dampedPower, Real.rpow_add hx, Real.rpow_one, Complex.ofReal_mul]
    ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := dampedPower p)
    (F' := derivative) hs (Eventually.of_forall (fun z => (dampedPower_measurable p z).aestronglyMeasurable))
    (dampedPower_integrable hp hb) ((dampedPower_measurable (p + 1) b).neg.aestronglyMeasurable)
    bound dom diff
  exact h.2.differentiableAt.differentiableWithinAt

private theorem laplace_real_axis {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    (∫ x in Ioi (0 : ℝ), dampedPower p (r : ℂ) x) =
      (r : ℂ) ^ (Complex.ofReal (-(p + 1))) * Complex.Gamma (Complex.ofReal (p + 1)) := by
  have base := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := Complex.ofReal (p + 1))
    (by rw [Complex.ofReal_re]; linarith) hr
  have subtract : Complex.ofReal (p + 1) - 1 = Complex.ofReal p := by
    push_cast
    ring
  have axis : (1 / (r : ℂ)) ^ Complex.ofReal (p + 1) = (r : ℂ) ^ Complex.ofReal (-(p + 1)) := by
    rw [one_div, ← Complex.ofReal_inv, ← Complex.ofReal_cpow (inv_nonneg.mpr hr.le),
      Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, Complex.ofReal_cpow hr.le]
  rw [subtract, axis] at base
  rw [← base]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  rw [dampedPower, Complex.ofReal_cpow ht.le]
  congr 2
  ring

/-- Math Workspace anchor: h-294588880432c9a0
The fractional-power Gamma evaluation extends to the actual right half-plane. -/
theorem dampedPower_gamma {p : ℝ} {b : ℂ} (hp : -1 < p) (hb : 0 < b.re) :
    (∫ x in Ioi (0 : ℝ), dampedPower p b x) =
      b ^ Complex.ofReal (-(p + 1)) * Complex.Gamma (Complex.ofReal (p + 1)) := by
  let H : Set ℂ := {z | 0 < z.re}
  let integral := fun z => ∫ x in Ioi (0 : ℝ), dampedPower p z x
  let formula := fun (z : ℂ) =>
    z ^ Complex.ofReal (-(p + 1)) * Complex.Gamma (Complex.ofReal (p + 1))
  have opened : IsOpen H := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have connected : IsPreconnected H :=
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  have f₁ : AnalyticOnNhd ℂ integral H := (laplace_differentiable hp).analyticOnNhd opened
  have hd : DifferentiableOn ℂ formula H := by
    intro z hz
    have hz' : z ∈ Complex.slitPlane := Or.inl hz
    exact (((hasDerivAt_id z).cpow_const hz').mul_const _).differentiableAt.differentiableWithinAt
  have f₂ := hd.analyticOnNhd opened
  have one_mem : (1 : ℂ) ∈ H := by simp [H]
  let approach := fun y : ℝ => (Complex.ofReal (1 + y))
  have cont : Continuous approach := Complex.continuous_ofReal.comp (continuous_const.add continuous_id)
  have lim : Tendsto approach (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa [approach] using (cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have accum : (1 : ℂ) ∈ closure ({z | integral z = formula z} \ {(1 : ℂ)}) := by
    apply mem_closure_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with y hy
    have ypos : 0 < y := hy
    have pos : 0 < 1 + y := by linarith
    refine ⟨laplace_real_axis hp pos, ?_⟩
    simp only [approach, mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj]
    linarith
  exact (f₁.eqOn_of_preconnected_of_mem_closure f₂ connected one_mem accum) hb

end
end MathLibrary.NumericalAnalysis.Quadrature.Stationary
