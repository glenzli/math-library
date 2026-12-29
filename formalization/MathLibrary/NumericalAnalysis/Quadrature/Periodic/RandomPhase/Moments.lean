import MathLibrary.NumericalAnalysis.Quadrature.Periodic.Fourier.Aliasing
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalProbability

/-! # The first two moments of the periodic rule with a uniform grid shift -/

open Filter MeasureTheory Set

namespace MathLibrary.NumericalAnalysis.Quadrature.Periodic

noncomputable section

section Synthesis

variable {T : ℝ} [Fact (0 < T)]

/-- Absolute Fourier synthesis as a sum in the space of continuous functions on the circle. -/
def circleSynthesis (c : ℤ → ℂ) : C(AddCircle T, ℂ) :=
  ∑' k : ℤ, c k • fourier k

private theorem summable_circleSynthesis {c : ℤ → ℂ} (absolute : Summable (fun k => ‖c k‖)) :
    Summable (fun k : ℤ => c k • (@fourier T k)) := by
  apply Summable.of_norm
  simpa only [norm_smul, fourier_norm, mul_one] using absolute

theorem circleSynthesis_apply {c : ℤ → ℂ} (absolute : Summable (fun k => ‖c k‖))
    (x : AddCircle T) :
    circleSynthesis c x = ∑' k : ℤ, c k * fourier k x := by
  change (ContinuousMap.evalCLM ℂ x) (∑' k : ℤ, c k • fourier k) = _
  rw [ContinuousLinearMap.map_tsum _ (summable_circleSynthesis absolute)]
  rfl

omit [Fact (0 < T)] in
private theorem norm_circleMode (k : ℤ) (x : AddCircle T) : ‖fourier k x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

/-- An absolutely summable sequence is recovered from the Fourier integrals of its synthesis. -/
theorem circleSynthesis_coefficient {c : ℤ → ℂ} (absolute : Summable (fun k => ‖c k‖)) (n : ℤ) :
    fourierCoeff (circleSynthesis (T := T) c) n = c n := by
  let term := fun k (x : AddCircle T) => fourier (-n) x * (c k * fourier k x)
  have integrable (k : ℤ) : Integrable (term k) AddCircle.haarAddCircle := by
    have h : Continuous (term k) :=
      (fourier (-n)).continuous.mul (continuous_const.mul (fourier k).continuous)
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have majorant : Summable (fun k => ∫ x : AddCircle T, ‖term k x‖ ∂AddCircle.haarAddCircle) := by
    simpa only [term, norm_mul, norm_circleMode, mul_one, one_mul, integral_const,
      probReal_univ, one_smul] using absolute
  calc
    _ = ∫ x : AddCircle T, (∑' k : ℤ, term k x) ∂AddCircle.haarAddCircle := by
      simp_rw [fourierCoeff, smul_eq_mul, circleSynthesis_apply absolute, term, tsum_mul_left]
    _ = ∑' k : ℤ, ∫ x : AddCircle T, term k x ∂AddCircle.haarAddCircle :=
      (integral_tsum_of_summable_integral_norm integrable majorant).symm
    _ = c n := by
      have compute (k : ℤ) : (∫ x : AddCircle T, term k x ∂AddCircle.haarAddCircle) =
          c k * (if n = k then 1 else 0) := by
        change fourierCoeff (fun x => c k * fourier k x) n = _
        rw [fourierCoeff.const_mul, fourierCoeff_fourier]
        simp [Pi.single_apply]
      simp_rw [compute]
      rw [tsum_eq_single n]
      · simp
      · intro k hk
        simp [hk.symm]

private theorem circleSynthesis_norm_sq {c : ℤ → ℂ} (absolute : Summable (fun k => ‖c k‖)) :
    (∫ x : AddCircle T, ‖circleSynthesis c x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑' k : ℤ, ‖c k‖ ^ 2 := by
  let G : C(AddCircle T, ℂ) := circleSynthesis c
  let g := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ G
  have calc_sum := tsum_sq_fourierCoeff g
  have ae := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle G
  have coeff (k : ℤ) : fourierCoeff g k = c k := by
    rw [fourierCoeff_congr_ae ae]
    exact circleSynthesis_coefficient absolute k
  rw [show (fun k : ℤ => ‖fourierCoeff g k‖ ^ 2) = (fun k => ‖c k‖ ^ 2) from
    funext fun k => by rw [coeff]] at calc_sum
  refine (integral_congr_ae ?_).trans calc_sum.symm
  exact ae.symm.mono fun _ eq => congrArg (fun z : ℂ => ‖z‖ ^ 2) eq

end Synthesis

/-- The width of the shift interval, one spacing of the grid. -/
def gridPeriod (N : ℕ) : ℝ :=
  2 * Real.pi / N

theorem gridPeriod_positive {N : ℕ} (positive : 0 < N) : 0 < gridPeriod N := by
  unfold gridPeriod
  exact div_pos (by positivity) (Nat.cast_pos.mpr positive)

/-- Normalized Lebesgue measure on the textbook's closed shift interval. -/
def shiftLaw (N : ℕ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Icc 0 (gridPeriod N))

theorem shiftLaw_isProbability {N : ℕ} (positive : 0 < N) : IsProbabilityMeasure (shiftLaw N) := by
  unfold shiftLaw
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · simpa [Real.volume_Icc] using gridPeriod_positive positive
  · simp [Real.volume_Icc]

private theorem integral_shiftLaw_circle {N : ℕ} [hN : Fact (0 < gridPeriod N)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : AddCircle (gridPeriod N) → E) :
    (∫ t : ℝ, g (t : AddCircle (gridPeriod N)) ∂shiftLaw N) =
      ∫ z, g z ∂AddCircle.haarAddCircle := by
  have on_circle : (∫ t in (0 : ℝ)..gridPeriod N, g (t : AddCircle (gridPeriod N))) =
      ∫ z, g z := by
    simpa only [zero_add] using AddCircle.intervalIntegral_preimage (gridPeriod N) 0 g
  rw [shiftLaw, ProbabilityTheory.cond, integral_smul_measure, Real.volume_Icc, sub_zero,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hN.out.le, ← restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le hN.out.le, on_circle, AddCircle.integral_haarAddCircle]

/-- The complex quadrature error as a function of the actual shifted grid start. -/
def periodicError (N : ℕ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  complexSampleMean N f t - complexPeriodMean f

private def aliasCoefficients (N : ℕ) (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  if k = 0 then 0 else fourierCoefficient f (k * (N : ℤ))

private theorem summable_aliasCoefficients {f : ℝ → ℂ} {N : ℕ} (positive : 0 < N)
    (absolute : Summable (fun k => ‖fourierCoefficient f k‖)) :
    Summable (fun k => ‖aliasCoefficients N f k‖) := by
  have hn : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (absolute.comp_injective (fun _ _ eq => mul_right_cancel₀ hn eq))
  by_cases hk : k = 0 <;> simp [aliasCoefficients, hk]

/-- A mode on the shift circle is the corresponding multiple of the physical grid frequency. -/
theorem grid_fourier (N : ℕ) (positive : 0 < N) (k : ℤ) (t : ℝ) :
    @fourier (gridPeriod N) k (t : AddCircle (gridPeriod N)) = fourierMode (k * (N : ℤ)) t := by
  rw [fourier_coe_apply, fourierMode, gridPeriod]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr positive.ne']

private theorem alias_sum_on_circle {f : ℝ → ℂ} {N : ℕ} (positive : 0 < N)
    (absolute : Summable (fun k => ‖fourierCoefficient f k‖))
    (represents : ∀ t, f t = ∑' k : ℤ, fourierCoefficient f k * fourierMode k t)
    [Fact (0 < gridPeriod N)] (t : ℝ) :
    periodicError N f t = circleSynthesis (aliasCoefficients N f) (t : AddCircle (gridPeriod N)) := by
  rw [periodicError, absolute_fourier_aliasing positive t absolute represents,
    circleSynthesis_apply (summable_aliasCoefficients positive absolute)]
  simp_rw [grid_fourier N positive]
  refine (tsum_subtype {k : ℤ | k ≠ 0} (fun k => fourierCoefficient f (k * (N : ℤ)) *
    fourierMode (k * (N : ℤ)) t)).trans ?_
  apply tsum_congr
  intro k
  by_cases hk : k = 0 <;> simp [aliasCoefficients, hk]

theorem continuous_periodicError {f : ℝ → ℂ} {N : ℕ} (positive : 0 < N)
    (absolute : Summable (fun k => ‖fourierCoefficient f k‖))
    (represents : ∀ t, f t = ∑' k : ℤ, fourierCoefficient f k * fourierMode k t) :
    Continuous (periodicError N f) := by
  letI : Fact (0 < gridPeriod N) := ⟨gridPeriod_positive positive⟩
  rw [funext (alias_sum_on_circle positive absolute represents)]
  exact (circleSynthesis (aliasCoefficients N f)).continuous.comp continuous_quotient_mk'

/-- Math Workspace anchor: h-61c608a319fa3e4e
A uniformly shifted periodic trapezoidal rule is unbiased. -/
theorem random_shift_unbiased {f : ℝ → ℂ} {N : ℕ} (positive : 0 < N)
    (absolute : Summable (fun k => ‖fourierCoefficient f k‖))
    (represents : ∀ t, f t = ∑' k : ℤ, fourierCoefficient f k * fourierMode k t) :
    (∫ t, complexSampleMean N f t ∂shiftLaw N) = complexPeriodMean f := by
  letI : Fact (0 < gridPeriod N) := ⟨gridPeriod_positive positive⟩
  letI := shiftLaw_isProbability positive
  let G : C(AddCircle (gridPeriod N), ℂ) := circleSynthesis (aliasCoefficients N f)
  have equals (t : ℝ) : complexSampleMean N f t = G (t : AddCircle (gridPeriod N)) + complexPeriodMean f :=
    sub_eq_iff_eq_add.mp (alias_sum_on_circle positive absolute represents t)
  have hG : Integrable (fun t : ℝ => G (t : AddCircle (gridPeriod N))) (shiftLaw N) := by
    have h := (G.continuous.comp continuous_quotient_mk').continuousOn.integrableOn_compact
      (μ := volume) (K := Icc (0 : ℝ) (gridPeriod N)) isCompact_Icc
    exact h.smul_measure (by simpa [Real.volume_Icc] using gridPeriod_positive positive)
  rw [funext equals, integral_add hG (integrable_const _), integral_shiftLaw_circle, integral_const]
  have g_zero : fourierCoeff G 0 = 0 := by
    rw [circleSynthesis_coefficient (summable_aliasCoefficients positive absolute)]
    simp [aliasCoefficients]
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at g_zero
  simp [g_zero]

/-- Math Workspace anchor: h-61c608a319fa3e4e
The mean-squared shifted error is the energy of the nonzero aliased Fourier coefficients. -/
theorem random_shift_mean_square {f : ℝ → ℂ} {N : ℕ} (positive : 0 < N)
    (absolute : Summable (fun k => ‖fourierCoefficient f k‖))
    (represents : ∀ t, f t = ∑' k : ℤ, fourierCoefficient f k * fourierMode k t) :
    (∫ t, ‖periodicError N f t‖ ^ 2 ∂shiftLaw N) =
      ∑' k : {k : ℤ // k ≠ 0}, ‖fourierCoefficient f (k.val * (N : ℤ))‖ ^ 2 := by
  letI : Fact (0 < gridPeriod N) := ⟨gridPeriod_positive positive⟩
  have equals := alias_sum_on_circle positive absolute represents
  simp_rw [equals]
  rw [integral_shiftLaw_circle (fun z => ‖circleSynthesis (aliasCoefficients N f) z‖ ^ 2),
    circleSynthesis_norm_sq (summable_aliasCoefficients positive absolute)]
  symm
  refine (tsum_subtype {k : ℤ | k ≠ 0} (fun k => ‖fourierCoefficient f (k * (N : ℤ))‖ ^ 2)).trans ?_
  apply tsum_congr
  intro k
  by_cases hk : k = 0 <;> simp [aliasCoefficients, hk]

end

end MathLibrary.NumericalAnalysis.Quadrature.Periodic
