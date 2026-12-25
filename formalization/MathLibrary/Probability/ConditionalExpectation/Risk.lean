import Mathlib.Probability.CondVar

open MeasureTheory
open scoped MeasureTheory

namespace MathLibrary.Probability

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}

/-- Equality of the weighted integrals against every bounded observable is
an equivalent test for a version of conditional expectation. -/
theorem ae_eq_condExp_iff_forall_integral_mul_eq [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {X M : Ω → ℝ} (hX : Integrable X μ) (hM : Integrable M μ) (hMm : Measurable[m] M) :
    M =ᵐ[μ] μ[X | m] ↔ ∀ (H : Ω → ℝ), Measurable[m] H → ∀ c : ℝ,
      (∀ ω, ‖H ω‖ ≤ c) → (∫ ω, H ω * M ω ∂μ) = ∫ ω, H ω * X ω ∂μ := by
  constructor
  · intro hEq H hHm c hBound
    have hPull := condExp_stronglyMeasurable_mul_of_bound hm hHm.stronglyMeasurable hX c
      (Filter.Eventually.of_forall hBound)
    calc
      (∫ ω, H ω * M ω ∂μ) = ∫ ω, H ω * (μ[X | m]) ω ∂μ :=
        integral_congr_ae (by filter_upwards [hEq] with ω hω; rw [hω])
      _ = ∫ ω, (μ[H * X | m]) ω ∂μ := integral_congr_ae hPull.symm
      _ = ∫ ω, H ω * X ω ∂μ := integral_condExp hm
  · intro h
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hX
      (fun _ _ _ ↦ hM.integrableOn) ?_ hMm.stronglyMeasurable.aestronglyMeasurable
    intro s hs _
    let H : Ω → ℝ := s.indicator (fun _ ↦ 1)
    have hHm : Measurable[m] H := measurable_const.indicator hs
    have hBound (ω : Ω) : ‖H ω‖ ≤ (1 : ℝ) := by
      by_cases hω : ω ∈ s <;> simp [H, hω]
    have hTest := h H hHm 1 hBound
    have hIndicator (f : Ω → ℝ) : H * f = s.indicator f := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [H, hω]
    change (∫ ω, (H * M) ω ∂μ) = ∫ ω, (H * X) ω ∂μ at hTest
    rw [hIndicator M, hIndicator X, integral_indicator (hm s hs),
      integral_indicator (hm s hs)] at hTest
    exact hTest

/-- An information-measurable square-integrable function is orthogonal to the
residual after conditional expectation under a finite measure. -/
theorem integral_mul_conditional_residual_eq_zero [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {X H : Ω → ℝ} (hX : MemLp X 2 μ) (hH : MemLp H 2 μ)
    (hHm : AEStronglyMeasurable[m] H μ) :
    (∫ ω, H ω * (X ω - (μ[X | m]) ω) ∂μ) = 0 := by
  let residual : Ω → ℝ := X - μ[X | m]
  have hResidual : MemLp residual 2 μ := hX.sub hX.condExp
  have hCondResidual : μ[residual | m] =ᵐ[μ] 0 := by
    have h := condExp_sub (hX.integrable (by norm_num)) (integrable_condExp (f := X) (m := m)) m
    rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp] at h
    simpa [residual] using h
  change (∫ ω, (H * residual) ω ∂μ) = 0
  rw [← integral_condExp hm (f := H * residual)]
  calc
    (∫ ω, (μ[H * residual | m]) ω ∂μ) = ∫ ω, (H * μ[residual | m]) ω ∂μ :=
      integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left hHm
        (hH.integrable_mul hResidual) (hResidual.integrable (by norm_num)))
    _ = ∫ ω, (0 : Ω → ℝ) ω ∂μ := integral_congr_ae (by
      filter_upwards [hCondResidual] with ω hω
      simp [hω])
    _ = 0 := integral_zero _ _

/-- Squared prediction loss decomposes into conditional-mean risk and the
squared distance to the conditional mean. The latter vanishes precisely up to
almost-everywhere equality. -/
theorem conditional_mean_squared_loss [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {X V : Ω → ℝ} (hX : MemLp X 2 μ) (hV : MemLp V 2 μ)
    (hVm : AEStronglyMeasurable[m] V μ) :
    (∫ ω, (X ω - V ω) ^ 2 ∂μ) =
        (∫ ω, (X ω - (μ[X | m]) ω) ^ 2 ∂μ) +
          (∫ ω, ((μ[X | m]) ω - V ω) ^ 2 ∂μ) ∧
      ((∫ ω, (X ω - (μ[X | m]) ω) ^ 2 ∂μ) ≤ (∫ ω, (X ω - V ω) ^ 2 ∂μ)) ∧
      ((∫ ω, (X ω - V ω) ^ 2 ∂μ) = (∫ ω, (X ω - (μ[X | m]) ω) ^ 2 ∂μ) ↔
        V =ᵐ[μ] μ[X | m]) := by
  let residual : Ω → ℝ := X - μ[X | m]
  let deviation : Ω → ℝ := μ[X | m] - V
  have hr : MemLp residual 2 μ := hX.sub hX.condExp
  have hd : MemLp deviation 2 μ := hX.condExp.sub hV
  have hdm : AEStronglyMeasurable[m] deviation μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.sub hVm
  have hcross : (∫ ω, deviation ω * residual ω ∂μ) = 0 :=
    integral_mul_conditional_residual_eq_zero hm hX hd hdm
  have hrr : Integrable (fun ω ↦ residual ω ^ 2) μ := hr.integrable_sq
  have hdd : Integrable (fun ω ↦ deviation ω ^ 2) μ := hd.integrable_sq
  have hrd : Integrable (fun ω ↦ 2 * (deviation ω * residual ω)) μ :=
    (hd.integrable_mul hr).const_mul 2
  have hsum : (∫ ω, (X ω - V ω) ^ 2 ∂μ) =
      (∫ ω, residual ω ^ 2 ∂μ) + (∫ ω, deviation ω ^ 2 ∂μ) := by
    calc
      (∫ ω, (X ω - V ω) ^ 2 ∂μ) =
          ∫ ω, (residual ω ^ 2 + deviation ω ^ 2) + 2 * (deviation ω * residual ω) ∂μ := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro ω
        simp only [residual, deviation, Pi.sub_apply]
        ring
      _ = (∫ ω, residual ω ^ 2 ∂μ) + (∫ ω, deviation ω ^ 2 ∂μ) := by
        calc
          (∫ ω, (residual ω ^ 2 + deviation ω ^ 2) + 2 * (deviation ω * residual ω) ∂μ) =
              (∫ ω, residual ω ^ 2 + deviation ω ^ 2 ∂μ) +
                (∫ ω, 2 * (deviation ω * residual ω) ∂μ) := integral_add (hrr.add hdd) hrd
          _ = _ := by rw [integral_add hrr hdd, integral_const_mul, hcross, mul_zero, add_zero]
  have hnonneg : 0 ≤ (∫ ω, deviation ω ^ 2 ∂μ) :=
    integral_nonneg (fun ω ↦ sq_nonneg (deviation ω))
  refine ⟨hsum, ?_, ?_⟩
  · change (∫ ω, residual ω ^ 2 ∂μ) ≤ _
    rw [hsum]
    exact le_add_of_nonneg_right hnonneg
  · change (∫ ω, (X ω - V ω) ^ 2 ∂μ) = (∫ ω, residual ω ^ 2 ∂μ) ↔ _
    rw [hsum, add_eq_left]
    have hdeviation : (∫ ω, deviation ω ^ 2 ∂μ) = 0 ↔
        (fun ω ↦ deviation ω ^ 2) =ᵐ[μ] 0 :=
      integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _) hdd
    rw [hdeviation]
    constructor
    · intro h
      filter_upwards [h] with ω hω
      simp only [deviation, Pi.sub_apply, Pi.zero_apply, pow_eq_zero_iff two_ne_zero,
        sub_eq_zero] at hω
      exact hω.symm
    · intro h
      filter_upwards [h] with ω hω
      simp [deviation, hω]

end MathLibrary.Probability
