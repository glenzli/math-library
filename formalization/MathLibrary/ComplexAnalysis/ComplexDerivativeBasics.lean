import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv

/-! # Difference quotients, continuity, and necessary Cauchy–Riemann equations -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Set
open scoped Asymptotics ComplexConjugate Topology

private theorem hasDerivAt_of_quotient_extension {f q : ℂ → ℂ} {z : ℂ}
    (hq : ContinuousAt q 0) (heq : ∀ h ≠ 0, (f (z + h) - f z) / h = q h) :
    HasDerivAt f (q 0) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul, ← div_eq_inv_mul]
  refine (hq.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  exact (heq h hh).symm

/-- Math Workspace anchor: h-0f7b0819fd40ee7b
The square function's exact difference quotient at every nonzero increment. -/
theorem square_difference_quotient (z : ℂ) {h : ℂ} (hh : h ≠ 0) :
    ((z + h) ^ 2 - z ^ 2) / h = 2 * z + h := by
  field_simp [hh]
  ring

/-- Math Workspace anchor: h-0f7b0819fd40ee7b
The difference quotient has error norm exactly equal to the increment norm. -/
theorem norm_square_difference_quotient_error (z : ℂ) {h : ℂ} (hh : h ≠ 0) :
    ‖((z + h) ^ 2 - z ^ 2) / h - 2 * z‖ = ‖h‖ := by
  rw [square_difference_quotient z hh, add_sub_cancel_left]

/-- Math Workspace anchor: h-0f7b0819fd40ee7b
The square function has complex derivative `2z` at every `z`. -/
theorem hasDerivAt_square_from_quotient (z : ℂ) : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
  have hcont : Continuous (fun h : ℂ => 2 * z + h) := continuous_const.add continuous_id
  simpa only [add_zero] using hasDerivAt_of_quotient_extension hcont.continuousAt
    (fun _ hh => square_difference_quotient z hh)

/-- Math Workspace anchor: h-0f7b0819fd40ee7b
The conjugation difference quotient is independent of the base point. -/
theorem conjugate_difference_quotient (z h : ℂ) :
    (conj (z + h) - conj z) / h = conj h / h := by
  rw [map_add, add_sub_cancel_left]

/-- Math Workspace anchor: h-0f7b0819fd40ee7b
Conjugation preserves the norm of every increment. -/
theorem norm_conjugate_increment (z h : ℂ) : ‖conj (z + h) - conj z‖ = ‖h‖ := by
  rw [map_add, add_sub_cancel_left, Complex.norm_conj]

/-- Math Workspace anchor: h-0f7b0819fd40ee7b
For a nonzero real increment the conjugation quotient is one. -/
theorem conjugate_quotient_real_axis (z : ℂ) {t : ℝ} (ht : t ≠ 0) :
    (conj (z + (t : ℂ)) - conj z) / (t : ℂ) = 1 := by
  rw [conjugate_difference_quotient, Complex.conj_ofReal, div_self (Complex.ofReal_ne_zero.mpr ht)]

/-- Math Workspace anchor: h-0f7b0819fd40ee7b
For a nonzero pure imaginary increment the conjugation quotient is negative one. -/
theorem conjugate_quotient_imaginary_axis (z : ℂ) {t : ℝ} (ht : t ≠ 0) :
    (conj (z + (t : ℂ) * I) - conj z) / ((t : ℂ) * I) = -1 := by
  have hne : (t : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) I_ne_zero
  rw [conjugate_difference_quotient, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_div, div_self hne]

private theorem tendsto_along_real_axis_multiple (u : ℂ) (hu : u ≠ 0) :
    Tendsto (fun t : ℝ => (t : ℂ) * u) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
  have hc : Continuous (fun t : ℝ => (t : ℂ) * u) := Complex.continuous_ofReal.mul continuous_const
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · exact eventually_mem_nhdsWithin.mono fun _ ht => mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) hu

/-- Math Workspace anchor: h-0f7b0819fd40ee7b
Conjugation has no complex derivative, by its two distinct axial difference quotient limits. -/
theorem not_differentiableAt_complex_conjugate (z : ℂ) : ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) z := by
  intro hd
  let L := deriv (conj : ℂ → ℂ) z
  have hquot : Tendsto (fun h : ℂ => (conj (z + h) - conj z) / h) (𝓝[≠] 0) (𝓝 L) := by
    simpa only [smul_eq_mul, ← div_eq_inv_mul] using hd.hasDerivAt.tendsto_slope_zero
  have hreal : Tendsto (fun t : ℝ => (conj (z + (t : ℂ) * 1) - conj z) / ((t : ℂ) * 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    refine (tendsto_const_nhds (x := (1 : ℂ))).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    simpa only [mul_one] using (conjugate_quotient_real_axis z ht).symm
  have himag : Tendsto (fun t : ℝ => (conj (z + (t : ℂ) * I) - conj z) / ((t : ℂ) * I))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-1)) := by
    refine (tendsto_const_nhds (x := (-1 : ℂ))).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (conjugate_quotient_imaginary_axis z ht).symm
  have hL₁ : L = 1 := tendsto_nhds_unique
    (hquot.comp (tendsto_along_real_axis_multiple 1 one_ne_zero)) hreal
  have hL₂ : L = -1 := tendsto_nhds_unique
    (hquot.comp (tendsto_along_real_axis_multiple I I_ne_zero)) himag
  exact (by norm_num : (1 : ℂ) ≠ -1) (hL₁.symm.trans hL₂)

/-- Math Workspace anchor: h-e2d2c270bc0c1262
The normalized error in the first-order approximation equals the difference quotient error. -/
theorem derivative_increment_error_ratio (f : ℂ → ℂ) (z L : ℂ) {h : ℂ} (hh : h ≠ 0) :
    ‖f (z + h) - f z - L * h‖ / ‖h‖ = ‖(f (z + h) - f z) / h - L‖ := by
  rw [← norm_div, sub_div, mul_div_cancel_right₀ _ hh]

/-- Math Workspace anchor: h-e2d2c270bc0c1262
The first-order remainder divided by the increment norm tends to zero. -/
theorem tendsto_derivative_increment_error_ratio {f : ℂ → ℂ} {z L : ℂ}
    (hf : HasDerivAt f L z) :
    Tendsto (fun h : ℂ => ‖f (z + h) - f z - L * h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  have hquot : Tendsto (fun h : ℂ => (f (z + h) - f z) / h) (𝓝[≠] 0) (𝓝 L) := by
    simpa only [smul_eq_mul, ← div_eq_inv_mul] using hf.tendsto_slope_zero
  have hlim := (hquot.sub_const L).norm
  rw [sub_self, norm_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  exact (derivative_increment_error_ratio f z L hh).symm

/-- Math Workspace anchor: h-e2d2c270bc0c1262
Complex differentiability implies continuity and the estimate from the source proof. -/
theorem continuousAt_with_derivative_increment_bound {f : ℂ → ℂ} {z L : ℂ} (hf : HasDerivAt f L z) :
    ContinuousAt f z ∧ ∀ᶠ h : ℂ in 𝓝 0, ‖f (z + h) - f z‖ ≤ (‖L‖ + 1) * ‖h‖ := by
  refine ⟨hf.continuousAt, ?_⟩
  have hsmall := hasDerivAt_iff_isLittleO_nhds_zero.mp hf
  simp only [smul_eq_mul] at hsmall
  filter_upwards [Asymptotics.isLittleO_iff.mp hsmall zero_lt_one] with h hh
  rw [one_mul] at hh
  calc
    ‖f (z + h) - f z‖ = ‖h * L + (f (z + h) - f z - h * L)‖ := by
      congr 1
      ring
    _ ≤ ‖h * L‖ + ‖f (z + h) - f z - h * L‖ := norm_add_le _ _
    _ ≤ ‖h‖ * ‖L‖ + ‖h‖ := by
      rw [norm_mul]
      exact add_le_add (le_refl _) hh
    _ = (‖L‖ + 1) * ‖h‖ := by ring

/-- The cubic in Example 2. -/
noncomputable def derivativeExampleCubic (z : ℂ) : ℂ := (1 - I) * z ^ 3 - 2 * I * z ^ 2 + (3 + I) * z - 4

/-- Math Workspace anchor: h-71bc59c6257bd481
The cubic's exact difference quotient, including all terms depending on the increment. -/
theorem derivativeExampleCubic_difference_quotient (z : ℂ) {h : ℂ} (hh : h ≠ 0) :
    (derivativeExampleCubic (z + h) - derivativeExampleCubic z) / h =
      (1 - I) * (3 * z ^ 2 + 3 * z * h + h ^ 2) - 2 * I * (2 * z + h) + (3 + I) := by
  unfold derivativeExampleCubic
  field_simp [hh]
  ring

/-- Math Workspace anchor: h-71bc59c6257bd481
Taking the limit of the cubic's quotient gives the stated derivative at every complex point. -/
theorem derivativeExampleCubic_hasDerivAt (z : ℂ) :
    HasDerivAt derivativeExampleCubic (3 * (1 - I) * z ^ 2 - 4 * I * z + 3 + I) z := by
  let q (h : ℂ) := (1 - I) * (3 * z ^ 2 + 3 * z * h + h ^ 2) - 2 * I * (2 * z + h) + (3 + I)
  have hcont : ContinuousAt q 0 := by unfold q; fun_prop
  convert hasDerivAt_of_quotient_extension hcont (fun _ hh => derivativeExampleCubic_difference_quotient z hh) using 1
  dsimp [q]
  ring

/-- Math Workspace anchor: h-97bc56bbb6f5be05
The four real coordinate partial derivatives obtained from a complex derivative. -/
theorem complexDerivative_coordinatePartials {f : ℂ → ℂ} {z L : ℂ} (hf : HasDerivAt f L z) :
    HasDerivAt (fun x : ℝ => (f ⟨x, z.im⟩).re) L.re z.re ∧
      HasDerivAt (fun y : ℝ => (f ⟨z.re, y⟩).re) (-L.im) z.im ∧
      HasDerivAt (fun x : ℝ => (f ⟨x, z.im⟩).im) L.im z.re ∧
      HasDerivAt (fun y : ℝ => (f ⟨z.re, y⟩).im) L.re z.im := by
  have hcoords (a b : ℝ) : (⟨a, b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * I := (Complex.re_add_im ⟨a, b⟩).symm
  have hreal : HasFDerivAt f (L • (1 : ℂ →L[ℝ] ℂ)) ((z.re : ℂ) + (z.im : ℂ) * I) := by
    simpa only [Complex.re_add_im] using hf.complexToReal_fderiv
  have hembed (t : ℝ) : HasDerivAt (fun a : ℝ => (a : ℂ)) 1 t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using (Complex.ofRealCLM.hasDerivAt (x := t))
  have hxArg : HasDerivAt (fun t : ℝ => (t : ℂ) + (z.im : ℂ) * I) 1 z.re := (hembed z.re).add_const _
  have hyArg : HasDerivAt (fun t : ℝ => (z.re : ℂ) + (t : ℂ) * I) I z.im := by
    simpa only [one_mul] using ((hembed z.im).mul_const I).const_add (z.re : ℂ)
  have hx : HasDerivAt (fun t : ℝ => f ((t : ℂ) + (z.im : ℂ) * I)) L z.re := by
    simpa [Function.comp_def, smul_eq_mul] using hreal.comp_hasDerivAt z.re hxArg
  have hy : HasDerivAt (fun t : ℝ => f ((z.re : ℂ) + (t : ℂ) * I)) (I * L) z.im := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hreal.comp_hasDerivAt z.im hyArg
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Function.comp_def, hcoords] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.re hx
  · simpa [Function.comp_def, hcoords, Complex.mul_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.im hy
  · simpa [Function.comp_def, hcoords] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.re hx
  · simpa [Function.comp_def, hcoords, Complex.mul_im] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.im hy

/-- Math Workspace anchor: h-97bc56bbb6f5be05
The necessary Cauchy–Riemann equations and both coordinate formulas for the derivative. -/
theorem complexDerivative_cauchyRiemann {f : ℂ → ℂ} {z L : ℂ} (hf : HasDerivAt f L z) :
    let ux := deriv (fun x : ℝ => (f ⟨x, z.im⟩).re) z.re
    let uy := deriv (fun y : ℝ => (f ⟨z.re, y⟩).re) z.im
    let vx := deriv (fun x : ℝ => (f ⟨x, z.im⟩).im) z.re
    let vy := deriv (fun y : ℝ => (f ⟨z.re, y⟩).im) z.im
    ux = vy ∧ uy = -vx ∧ L = (ux : ℂ) + (vx : ℂ) * I ∧ L = (vy : ℂ) - (uy : ℂ) * I := by
  dsimp
  obtain ⟨hux, huy, hvx, hvy⟩ := complexDerivative_coordinatePartials hf
  rw [hux.deriv, huy.deriv, hvx.deriv, hvy.deriv]
  refine ⟨rfl, rfl, (Complex.re_add_im L).symm, ?_⟩
  simp

/-- Math Workspace anchor: h-97bc56bbb6f5be05
The coordinate partial derivatives of conjugation exhibit the sign conflict in the source. -/
theorem conjugation_coordinate_sign_conflict (z : ℂ) :
    HasDerivAt (fun x : ℝ => (conj (⟨x, z.im⟩ : ℂ)).re) 1 z.re ∧
      HasDerivAt (fun y : ℝ => (conj (⟨z.re, y⟩ : ℂ)).im) (-1) z.im := by
  exact ⟨by simpa using hasDerivAt_id z.re, by simpa using (hasDerivAt_id z.im).neg⟩

end MathLibrary.ComplexAnalysis
