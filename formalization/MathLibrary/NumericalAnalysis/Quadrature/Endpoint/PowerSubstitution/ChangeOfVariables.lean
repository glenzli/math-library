import MathLibrary.NumericalAnalysis.Quadrature.Simpson.Error.Composite
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Power substitutions at an integrable endpoint singularity -/

open MeasureTheory Polynomial Set intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Simpson
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.Endpoint

noncomputable section

abbrev unitInterval : Set ℝ := Icc 0 1

/-- The exponent after including the Jacobian of `x = t^p`. -/
def substitutedExponent (α : ℝ) (p : ℕ) : ℝ := (p : ℝ) * (α + 1) - 1

/-- The transformed integrand, expressed by one power whose value at zero is used if continuous. -/
def substitutedIntegrand (v : ℝ → ℝ) (α : ℝ) (p : ℕ) (t : ℝ) : ℝ :=
  (p : ℝ) * t ^ substitutedExponent α p * v (t ^ p)

private theorem positive_power_jacobian (α : ℝ) {p : ℕ} (positive : 0 < p)
    (v : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    ((t ^ p) ^ α * v (t ^ p)) * ((p : ℝ) * t ^ (p - 1)) = substitutedIntegrand v α p t := by
  have exponent : substitutedExponent α p = (p : ℝ) * α + ((p - 1 : ℕ) : ℝ) := by
    rw [substitutedExponent, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr positive.ne'), Nat.cast_one]
    ring
  rw [substitutedIntegrand, exponent, Real.rpow_add ht, Real.rpow_mul ht.le,
    Real.rpow_natCast, Real.rpow_natCast]
  ring

private theorem endpoint_integrable {v : ℝ → ℝ} {α : ℝ} (hα : -1 < α)
    (continuous : ContinuousOn v unitInterval) :
    IntervalIntegrable (fun x => x ^ α * v x) volume 0 1 := by
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) continuous.norm
  have majorant := (intervalIntegrable_rpow' (a := 0) (b := 1) hα).const_mul ‖v y‖
  apply majorant.mono_fun
  · rw [uIoc_of_le zero_le_one]
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    exact (continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (mem_Ioc.mp hx).1))).mul
      (continuous.mono Ioc_subset_Icc_self)
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul, norm_mul, Real.norm_eq_abs ‖v y‖, abs_of_nonneg (norm_nonneg _),
      mul_comm ‖v y‖]
    exact mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hy x (Ioc_subset_Icc_self hx)) (norm_nonneg _)

/-- Math Workspace anchor: h-e5849c11eb1ea5c8
The source power substitution preserves the integral and makes its endpoint exponent explicit. -/
theorem endpoint_power_substitution {v : ℝ → ℝ} {α : ℝ} {p : ℕ} (hα : -1 < α)
    (positive : 0 < p) (continuous : ContinuousOn v unitInterval) :
    IntervalIntegrable (fun x => x ^ α * v x) volume 0 1 ∧
      IntervalIntegrable (substitutedIntegrand v α p) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, x ^ α * v x) = ∫ t in (0 : ℝ)..1, substitutedIntegrand v α p t := by
  let power := fun x : ℝ => x ^ p
  let jacobian := fun t : ℝ => (p : ℝ) * t ^ (p - 1)
  let g := fun x : ℝ => x ^ α * v x
  have continuous_power : ContinuousOn power (uIcc (0 : ℝ) 1) := (continuous_id.pow p).continuousOn
  have derivative : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt power (jacobian t) t := by
    intro t _
    simpa only [power, jacobian, id_eq, mul_one] using (hasDerivAt_id t).pow p
  have nonnegative : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), 0 ≤ jacobian t := by
    intro t ht
    have ht0 : 0 ≤ t := (by simpa only [min_eq_left zero_le_one] using (mem_Ioo.mp ht).1 : 0 < t).le
    dsimp [jacobian]
    positivity
  have zero_endpoint : power 0 = 0 := zero_pow positive.ne'
  have one_endpoint : power 1 = 1 := one_pow _
  have both := integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := g) continuous_power derivative nonnegative
  have exchanged := integral_comp_mul_deriv_of_deriv_nonneg (g := g) continuous_power derivative nonnegative
  rw [zero_endpoint, one_endpoint] at both exchanged
  have integrable := endpoint_integrable hα continuous
  have match_integrands : (fun t => (g ∘ power) t * jacobian t) =ᵐ[volume.restrict (uIoc 0 1)]
      substitutedIntegrand v α p := by
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact positive_power_jacobian α positive v (mem_Ioc.mp ht).1
  exact ⟨integrable, (both.mpr integrable).congr_ae match_integrands,
    exchanged.symm.trans (integral_congr_ae_restrict match_integrands)⟩

private theorem power_stays_in_unit (p : ℕ) : MapsTo (fun t : ℝ => t ^ p) unitInterval unitInterval := by
  intro t ht
  exact ⟨pow_nonneg ht.1 _, pow_le_one₀ ht.1 ht.2⟩

/-- Math Workspace anchor: h-b00f7a3e527da5ba
Either exponent condition gives four continuous derivatives on the closed interval. -/
theorem substituted_contDiffOn {v : ℝ → ℝ} {α : ℝ} {p : ℕ}
    (smooth : ContDiffOn ℝ 4 v unitInterval)
    (exponent : (∃ k : ℕ, substitutedExponent α p = (k : ℝ)) ∨ 4 ≤ substitutedExponent α p) :
    ContDiffOn ℝ 4 (substitutedIntegrand v α p) unitInterval := by
  have power : ContDiffOn ℝ 4 (fun t : ℝ => t ^ p) unitInterval := (contDiff_id.pow p).contDiffOn
  have weight : ContDiffOn ℝ 4 (fun t : ℝ => t ^ substitutedExponent α p) unitInterval := by
    rcases exponent with ⟨k, hk⟩ | h
    · simp only [hk, Real.rpow_natCast]
      exact (contDiff_id.pow k).contDiffOn
    · apply (contDiff_id.contDiffOn : ContDiffOn ℝ 4 id unitInterval).rpow_const_of_le
      simpa using h
  exact (contDiffOn_const.mul weight).mul (smooth.comp power (power_stays_in_unit p))

private theorem simpson_smoothness {f : ℝ → ℝ} (smooth : ContDiffOn ℝ 4 f unitInterval) :
    C4OnInterval f (iteratedDerivWithin 1 f unitInterval) (iteratedDerivWithin 2 f unitInterval)
      (iteratedDerivWithin 3 f unitInterval) (iteratedDerivWithin 4 f unitInterval) 0 1 := by
  have unique : UniqueDiffOn ℝ unitInterval := uniqueDiffOn_Icc zero_lt_one
  have next (j : ℕ) (hj : j < 4) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (iteratedDerivWithin j f unitInterval)
        (iteratedDerivWithin (j + 1) f unitInterval x) x := by
    rw [iteratedDerivWithin_succ]
    have differentiable := smooth.differentiableOn_iteratedDerivWithin (m := j)
      (by exact_mod_cast hj) unique x (Ioo_subset_Icc_self hx)
    exact differentiable.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  refine ⟨smooth.continuousOn, smooth.continuousOn_iteratedDerivWithin (by decide) unique,
    smooth.continuousOn_iteratedDerivWithin (by decide) unique,
    smooth.continuousOn_iteratedDerivWithin (by decide) unique,
    smooth.continuousOn_iteratedDerivWithin (by decide) unique, ?_,
    fun _ => next 1 (by decide), fun _ => next 2 (by decide), fun _ => next 3 (by decide)⟩
  intro x hx
  simpa only [iteratedDerivWithin_zero] using next 0 (by decide) hx

/-- Math Workspace anchor: h-b00f7a3e527da5ba
With the continuous endpoint value, the original integral has the stated Simpson error bound. -/
theorem endpoint_simpson_max_error {v : ℝ → ℝ} {α : ℝ} {p m : ℕ}
    (hα : -1 < α) (positive : 0 < p) (mesh : 0 < m) (smooth : ContDiffOn ℝ 4 v unitInterval)
    (exponent : (∃ k : ℕ, substitutedExponent α p = (k : ℝ)) ∨ 4 ≤ substitutedExponent α p) :
    let G := substitutedIntegrand v α p
    let d₄ := iteratedDerivWithin 4 G unitInterval
    ∃ y ∈ unitInterval, (∀ x ∈ unitInterval, |d₄ x| ≤ |d₄ y|) ∧
      |(∫ x in (0 : ℝ)..1, x ^ α * v x) - simpsonComposite G m 0 1| ≤
        (smallStep 0 1 m) ^ 4 / 180 * |d₄ y| := by
  intro G d₄
  have relation := (endpoint_power_substitution hα positive smooth.continuousOn).2.2
  rw [relation]
  obtain ⟨y, inside, maximum, error⟩ := simpsonComposite_max_error zero_lt_one mesh
    (simpson_smoothness (substituted_contDiffOn smooth exponent))
  exact ⟨y, inside, maximum, by simpa only [simpsonCompositeError, sub_zero, one_mul] using error⟩

/-- The continuous quadratic obtained by the square substitution in Exercise 13.1. -/
def smoothSquareProfile (t : ℝ) : ℝ := 2 * (1 + t ^ 2)

/-- Math Workspace anchor: h-d51d27bcd879a995
The Jacobian cancels the square-root singularity at every positive transformed point. -/
theorem sqrt_integrand_transformed {t : ℝ} (positive : 0 < t) :
    (1 + t ^ 2) / Real.sqrt (t ^ 2) * (2 * t) = smoothSquareProfile t := by
  rw [smoothSquareProfile, Real.sqrt_sq positive.le]
  field_simp

/-- Math Workspace anchor: h-28e73f16d85f9257
The original singular integral equals the integral of the smooth quadratic and equals `8/3`. -/
theorem sqrt_endpoint_integral :
    (∫ x in (0 : ℝ)..1, (1 + x) / Real.sqrt x) = (∫ t in (0 : ℝ)..1, smoothSquareProfile t) ∧
      (∫ t in (0 : ℝ)..1, smoothSquareProfile t) = 8 / 3 := by
  constructor
  · let power := fun x : ℝ => x ^ 2
    let jac := fun x : ℝ => 2 * x
    have derivative (t : ℝ) (_ : t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1)) :
        HasDerivAt power (jac t) t := by
      simpa [power, jac, pow_one] using (hasDerivAt_id t).pow 2
    have positive (t : ℝ) (ht : t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1)) : 0 ≤ jac t := by
      have ht0 : 0 < t := by simpa only [min_eq_left zero_le_one] using (mem_Ioo.mp ht).1
      dsimp [jac]
      positivity
    have substitution := integral_comp_mul_deriv_of_deriv_nonneg
      (f := power) (g := fun x => (1 + x) / Real.sqrt x) (continuous_id.pow 2).continuousOn derivative positive
    rw [show power 0 = 0 by norm_num [power], show power 1 = 1 by norm_num [power]] at substitution
    refine substitution.symm.trans (integral_congr_ae ?_)
    filter_upwards [] with t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact sqrt_integrand_transformed ht.1
  · simp only [smoothSquareProfile]
    have power_integrable : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 1 :=
      (continuous_id.pow 2).intervalIntegrable 0 1
    have const_integrable : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_const
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add const_integrable power_integrable,
      intervalIntegral.integral_const, integral_pow]
    norm_num

/-- Math Workspace anchor: h-d51d27bcd879a995
Every positive number of uniform Simpson panels integrates the transformed quadratic exactly. -/
theorem sqrt_simpson_exact {m : ℕ} (mesh : 0 < m) : simpsonComposite smoothSquareProfile m 0 1 = 8 / 3 := by
  let p : ℝ[X] := C 2 * (1 + X ^ 2)
  have degree : p.natDegree ≤ 3 := by
    change (C (2 : ℝ) * (1 + X ^ 2)).natDegree ≤ 3
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    refine (natDegree_add_le _ _).trans ?_
    simp
  have evaluation : p.eval = smoothSquareProfile := by
    funext x
    simp [p, smoothSquareProfile]
  have exactness := (simpsonComposite_precision zero_lt_one mesh).1 p degree
  rwa [evaluation, sqrt_endpoint_integral.2] at exactness

/-- Math Workspace anchor: h-ee70d35563373d2f
For α = −3/4 the nonnegative integer condition holds exactly at positive multiples of four. -/
theorem quarter_exponent_iff {p : ℕ} (positive : 0 < p) :
    (∃ k : ℕ, substitutedExponent (-3 / 4) p = (k : ℝ)) ↔ 4 ∣ p := by
  have formula : substitutedExponent (-3 / 4) p = (p : ℝ) / 4 - 1 := by
    rw [substitutedExponent]
    ring
  rw [formula]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    have hp : (p : ℝ) = (4 : ℝ) * ((k : ℝ) + 1) := by linarith
    exact_mod_cast hp
  · rintro ⟨k, rfl⟩
    have k_pos : 1 ≤ k := by omega
    refine ⟨k - 1, ?_⟩
    rw [Nat.cast_sub k_pos, Nat.cast_mul]
    push_cast
    ring

/-- Math Workspace anchor: h-4b61290a9e35fe5b
The two first admissible positive integers are `4` and `20`, respectively. -/
theorem quarter_exponent_minima :
    IsLeast {p : ℕ | 0 < p ∧ ∃ k : ℕ, substitutedExponent (-3 / 4) p = (k : ℝ)} 4 ∧
    IsLeast {p : ℕ | 0 < p ∧ 4 ≤ substitutedExponent (-3 / 4) p} 20 ∧
    substitutedExponent (-3 / 4) 4 = 0 := by
  have formula (p : ℕ) : substitutedExponent (-3 / 4) p = (p : ℝ) / 4 - 1 := by
    rw [substitutedExponent]
    ring
  refine ⟨⟨⟨by decide, ⟨0, by norm_num [substitutedExponent]⟩⟩, ?_⟩,
    ⟨⟨by decide, by norm_num [substitutedExponent]⟩, ?_⟩, by norm_num [substitutedExponent]⟩
  · intro p hp
    obtain ⟨k, hk⟩ := (quarter_exponent_iff hp.1).mp hp.2
    have positive : 0 < p := hp.1
    omega
  · intro p hp
    have threshold := hp.2
    rw [formula] at threshold
    have hp' : (20 : ℝ) ≤ (p : ℝ) := by linarith
    exact_mod_cast hp'

end
end MathLibrary.NumericalAnalysis.Quadrature.Endpoint
