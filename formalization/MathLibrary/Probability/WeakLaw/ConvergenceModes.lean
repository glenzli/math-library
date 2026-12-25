import MathLibrary.Probability.WeakLaw.SampleMean

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory Topology

namespace MathLibrary.Probability.WeakLaw

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean-square convergence includes the second-moment conditions for each variable and its limit. -/
def MeanSquareConverges (μ : Measure Ω) (Y : ℕ → Ω → ℝ) (Z : Ω → ℝ) : Prop :=
  (∀ n, MemLp (Y n) 2 μ) ∧ MemLp Z 2 μ ∧
    Tendsto (fun n ↦ ∫ w, (Y n w - Z w) ^ 2 ∂μ) atTop (𝓝 0)

/-- Almost-everywhere convergence on a probability space is convergence on a single
measurable event of probability one. -/
theorem ae_tendsto_iff_full_event (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (Z : Ω → ℝ) :
    (∀ᵐ w ∂μ, Tendsto (fun n ↦ Y n w) atTop (𝓝 (Z w))) ↔
      ∃ A : Set Ω, MeasurableSet A ∧ μ A = 1 ∧
        ∀ w ∈ A, Tendsto (fun n ↦ Y n w) atTop (𝓝 (Z w)) := by
  constructor
  · intro h
    obtain ⟨B,hSub,hB,hNull⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
    have hFull : μ Bᶜ = 1 := by
      rw [measure_compl hB (measure_ne_top _ _),measure_univ,hNull,tsub_zero]
    refine ⟨Bᶜ,hB.compl,hFull,?_⟩
    intro w hw
    by_contra hw'
    exact hw (hSub hw')
  · rintro ⟨A,hA,hFull,h⟩
    have hAE : ∀ᵐ w ∂μ, w ∈ A := (ae_iff_prob_eq_one hA.mem).mpr hFull
    filter_upwards [hAE] with w hw using h w hw

/-- Markov's inequality applied to the squared error yields convergence in probability. -/
theorem MeanSquareConverges.tendstoInMeasure {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} (h : MeanSquareConverges μ Y Z) :
    TendstoInMeasure μ Y atTop Z := by
  obtain ⟨hY,hZ,hLimit⟩ := h
  rw [tendstoInMeasure_iff_measureReal_norm]
  simp only [Real.norm_eq_abs]
  intro ε hε
  have hUpper : Tendsto (fun n ↦ (∫ w, (Y n w - Z w) ^ 2 ∂μ) / ε ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div] using hLimit.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
  have hEq : {w | ε ^ 2 ≤ (Y n w - Z w) ^ 2} = {w | ε ≤ |Y n w - Z w|} := by
    ext w
    change ε ^ 2 ≤ (Y n w - Z w) ^ 2 ↔ ε ≤ |Y n w - Z w|
    rw [← sq_abs (Y n w - Z w), sq_le_sq₀ hε.le (abs_nonneg _)]
  have hLp : MemLp (fun w ↦ Y n w - Z w) 2 μ := (hY n).sub hZ
  have hBound := (markov_real_strict_and_capped hLp.integrable_sq
    (Eventually.of_forall (fun w ↦ sq_nonneg (Y n w - Z w))) (show 0 < ε ^ 2 by positivity)).1
  exact hEq ▸ hBound.trans (min_le_right _ _)

/-- The finite-variance IID sample means also converge in mean square to the common mean. -/
theorem weak_law_mean_square_iid (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hIndep : iIndepFun X μ) (hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ) (h0 : MemLp (X 0) 2 μ) :
    MeanSquareConverges μ (prefixSampleMean X) (fun _ ↦ ∫ w, X 0 w ∂μ) := by
  have hPair : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ) := fun _ _ h ↦ hIndep.indepFun h
  refine ⟨?_,memLp_const _,?_⟩
  · intro n
    rcases n with _ | n
    · have hZero : prefixSampleMean X 0 = (fun _ ↦ 0) := by
        funext w
        simp [prefixSampleMean,finiteSampleMean]
      rw [hZero]
      exact memLp_const _
    · exact (prefixSampleMean_moments_identDistrib μ X hPair hIdent h0 (Nat.succ_pos _)).1
  · apply (tendsto_const_div_atTop_nhds_zero_nat (Var[X 0; μ])).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (prefixSampleMean_squared_error μ X hPair hIdent h0 (by omega)).symm

end MathLibrary.Probability.WeakLaw
