import MathLibrary.Probability.ConditionalExpectation.ObservedMean
import MathLibrary.Probability.ConditionalExpectation.Risk

/-!
# Squared prediction loss for a finite set of observation labels
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ProbabilityTheory

namespace MathLibrary.Probability.JointDistributions.Exercises

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {Y : Ω → E}

/-- The within-label variance is the observed mean of the squared residual. -/
noncomputable def finiteGroupVariance (μ : Measure Ω) (X : Ω → ℝ) (Y : Ω → E) : E → ℝ :=
  observedMean μ (fun ω ↦ (X ω - observedMean μ X Y (Y ω)) ^ 2) Y

private theorem memLp_of_finite_range {f : Ω → ℝ} (hf : Measurable f)
    (hRange : (Set.range f).Finite) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := (hRange.image (fun x : ℝ ↦ ‖x‖)).bddAbove
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ (fun ω ↦ hC ⟨f ω, mem_range_self _, rfl⟩))

private theorem finiteGroup_residual_integrable (hX : MemLp X 2 μ) (hY : Measurable Y) :
    Integrable (fun ω ↦ (X ω - observedMean μ X Y (Y ω)) ^ 2) μ := by
  have hM := observedMean_ae_eq_condExp (hX.integrable (by norm_num)) hY
  have hMem : MemLp (observedMean μ X Y ∘ Y) 2 μ := MemLp.ae_eq hM.symm hX.condExp
  exact (hX.sub hMem).integrable_sq

/-- At each positive-mass label the two observable functions equal the normalized fiber moments. -/
theorem finiteGroup_moments_at_atom [MeasurableSingletonClass E] (hX : MemLp X 2 μ)
    (hY : Measurable Y) {y : E} (hy : 0 < (μ.map Y) {y}) :
    observedMean μ X Y y =
      (∫ ω in Y ⁻¹' {y}, X ω ∂μ) / (μ.map Y).real {y} ∧
    finiteGroupVariance μ X Y y =
      (∫ ω in Y ⁻¹' {y}, (X ω - observedMean μ X Y y) ^ 2 ∂μ) / (μ.map Y).real {y} := by
  have hInt := hX.integrable (by norm_num)
  have hR := finiteGroup_residual_integrable hX hY
  refine ⟨observedMean_at_atom hInt hY hy.ne' observedMean_measurable
    (observedMean_ae_eq_condExp hInt hY), ?_⟩
  unfold finiteGroupVariance
  rw [observedMean_at_atom hR hY hy.ne' observedMean_measurable (observedMean_ae_eq_condExp hR hY)]
  congr 1
  apply setIntegral_congr_fun (hY (measurableSet_singleton y))
  intro ω hω
  change Y ω = y at hω
  simp only [hω]

omit [IsProbabilityMeasure μ] in
private theorem ae_eq_on_positive_labels [Finite E] [DiscreteMeasurableSpace E]
    (hY : Measurable Y) (a m : E → ℝ) :
    (a ∘ Y) =ᵐ[μ] (m ∘ Y) ↔ ∀ y, 0 < (μ.map Y) {y} → a y = m y := by
  have hEq : MeasurableSet {y | a y = m y} := MeasurableSet.of_discrete
  change (∀ᵐ ω ∂μ, a (Y ω) = m (Y ω)) ↔ _
  rw [← ae_map_iff hY.aemeasurable hEq, ae_iff]
  constructor
  · intro h y hy
    by_contra hne
    have hle : ({y} : Set E) ⊆ {z | ¬a z = m z} := by
      simpa only [singleton_subset_iff] using hne
    exact (not_le_of_gt hy) (h ▸ measure_mono hle)
  · intro h
    have hUnion : {y | ¬a y = m y} = ⋃ y : {y // a y ≠ m y}, {(y : E)} := by
      ext y
      simp only [mem_setOf_eq, mem_iUnion, mem_singleton_iff, Subtype.exists]
      constructor
      · exact fun hy ↦ ⟨y, hy, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact hz
    rw [hUnion]
    apply measure_iUnion_null
    intro y
    by_contra hy
    exact y.property (h y (pos_iff_ne_zero.mpr hy))

/-- Group-dependent squared loss decomposes into within-group variance and a squared
distance to the group mean. Every optimizer agrees with that mean on the positive labels. -/
theorem finiteGroup_prediction_risk [Finite E] [DiscreteMeasurableSpace E]
    (hX : MemLp X 2 μ) (hY : Measurable Y) (a : E → ℝ) :
    let m := observedMean μ X Y
    let v := finiteGroupVariance μ X Y
    let risk := ∫ ω, (X ω - a (Y ω)) ^ 2 ∂μ
    let optimum := ∫ ω, v (Y ω) ∂μ
    risk = optimum + (∫ ω, (m (Y ω) - a (Y ω)) ^ 2 ∂μ) ∧
      optimum ≤ risk ∧
      (risk = optimum ↔ ∀ y, 0 < (μ.map Y) {y} → a y = m y) := by
  dsimp only
  let A := a ∘ Y
  let m := observedMean μ X Y
  have hA : Measurable a := Measurable.of_discrete
  have hALp : MemLp A 2 μ := by
    have hRange : Set.range A ⊆ Set.range a := by
      rintro _ ⟨ω, rfl⟩
      exact mem_range_self (Y ω)
    exact memLp_of_finite_range (hA.comp hY) ((finite_range a).subset hRange)
  have hAmeas : AEStronglyMeasurable[MeasurableSpace.comap Y inferInstance] A μ :=
    (hA.comp (comap_measurable Y)).stronglyMeasurable.aestronglyMeasurable
  have hM : (fun ω ↦ m (Y ω)) =ᵐ[μ] μ[X | MeasurableSpace.comap Y inferInstance] :=
    observedMean_ae_eq_condExp (hX.integrable (by norm_num)) hY
  have hR := finiteGroup_residual_integrable hX hY
  have hVar : (∫ ω, finiteGroupVariance μ X Y (Y ω) ∂μ) =
      ∫ ω, (X ω - (μ[X | MeasurableSpace.comap Y inferInstance]) ω) ^ 2 ∂μ := by
    calc
      _ = ∫ ω, (μ[(fun w ↦ (X w - m (Y w)) ^ 2) | MeasurableSpace.comap Y inferInstance]) ω ∂μ :=
        integral_congr_ae (observedMean_ae_eq_condExp hR hY)
      _ = ∫ ω, (X ω - m (Y ω)) ^ 2 ∂μ := integral_condExp hY.comap_le
      _ = _ := integral_congr_ae (by
        filter_upwards [hM] with ω hω
        change m (Y ω) = _ at hω
        rw [hω])
  have hGap : (∫ ω, ((μ[X | MeasurableSpace.comap Y inferInstance]) ω - A ω) ^ 2 ∂μ) =
      ∫ ω, (m (Y ω) - a (Y ω)) ^ 2 ∂μ :=
    integral_congr_ae (by
      filter_upwards [hM] with ω hω
      change m (Y ω) = _ at hω
      rw [← hω]
      rfl)
  obtain ⟨hDecomp, hLe, hEq⟩ := conditional_mean_squared_loss hY.comap_le hX hALp hAmeas
  refine ⟨hDecomp.trans (congrArg₂ (· + ·) hVar.symm hGap), hVar.trans_le hLe, ?_⟩
  change ((∫ ω, (X ω - A ω) ^ 2 ∂μ) = ∫ ω, finiteGroupVariance μ X Y (Y ω) ∂μ) ↔
    ∀ y, 0 < (μ.map Y) {y} → a y = m y
  rw [hVar, hEq, ← ae_eq_on_positive_labels hY a m]
  exact ⟨fun he ↦ he.trans hM.symm, fun he ↦ he.trans hM⟩

/-- The constant-predictor loss is the variance plus the squared error of its reported mean. -/
theorem finitePrediction_constant_risk (hX : MemLp X 2 μ) (c : ℝ) :
    (∫ ω, (X ω - c) ^ 2 ∂μ) = Var[X; μ] + ((∫ ω, X ω ∂μ) - c) ^ 2 := by
  have hC : AEStronglyMeasurable[⊥] (fun _ : Ω ↦ c) μ :=
    stronglyMeasurable_const.aestronglyMeasurable
  have h := (conditional_mean_squared_loss bot_le hX (memLp_const c) hC).1
  rw [condExp_bot, ← variance_eq_integral hX.aemeasurable, integral_const,
    probReal_univ, one_smul] at h
  exact h

/-- The two minima are attained by the group mean and the unconditional mean,
and the minima coincide exactly when all positive-mass group means agree with the latter. -/
theorem finiteGroup_prediction_optima [Finite E] [DiscreteMeasurableSpace E]
    (hX : MemLp X 2 μ) (hY : Measurable Y) :
    let mean := ∫ ω, X ω ∂μ
    let m := observedMean μ X Y
    let optimum := ∫ ω, finiteGroupVariance μ X Y (Y ω) ∂μ
    IsLeast (Set.range (fun a : E → ℝ ↦ ∫ ω, (X ω - a (Y ω)) ^ 2 ∂μ)) optimum ∧
    IsLeast (Set.range (fun c : ℝ ↦ ∫ ω, (X ω - c) ^ 2 ∂μ)) (Var[X; μ]) ∧
    (∀ c : ℝ, (∫ ω, (X ω - c) ^ 2 ∂μ) = Var[X; μ] ↔ c = mean) ∧
    (Var[X; μ] = optimum ↔ ∀ y, 0 < (μ.map Y) {y} → m y = mean) := by
  dsimp only
  let mean := ∫ ω, X ω ∂μ
  let m := observedMean μ X Y
  have hConst c : (∫ ω, (X ω - c) ^ 2 ∂μ) = Var[X; μ] + (mean - c) ^ 2 :=
    finitePrediction_constant_risk hX c
  have hMin : (∫ ω, (X ω - mean) ^ 2 ∂μ) = Var[X; μ] := by
    simpa using hConst mean
  refine ⟨⟨⟨m, (finiteGroup_prediction_risk hX hY m).2.2.mpr (fun _ _ ↦ rfl)⟩, ?_⟩,
    ⟨⟨mean, hMin⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact (finiteGroup_prediction_risk hX hY a).2.1
  · rintro _ ⟨c, rfl⟩
    change Var[X; μ] ≤ ∫ ω, (X ω - c) ^ 2 ∂μ
    rw [hConst]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro c
    rw [hConst, add_eq_left, pow_eq_zero_iff two_ne_zero, sub_eq_zero, eq_comm]
  · rw [← hMin]
    simpa only [eq_comm] using (finiteGroup_prediction_risk hX hY (fun _ ↦ mean)).2.2

/-- Averaging the group means recovers the overall mean, and the loss at the
overall mean decomposes into the weighted within-group and between-group variances. -/
theorem finiteGroup_mean_and_variance [Finite E] [DiscreteMeasurableSpace E]
    (hX : MemLp X 2 μ) (hY : Measurable Y) :
    let m := observedMean μ X Y
    (∫ ω, m (Y ω) ∂μ) = (∫ ω, X ω ∂μ) ∧
      Var[X; μ] = (∫ ω, finiteGroupVariance μ X Y (Y ω) ∂μ) + Var[m ∘ Y; μ] := by
  dsimp only
  let mean := ∫ ω, X ω ∂μ
  let m := observedMean μ X Y
  have hM : (∫ ω, m (Y ω) ∂μ) = mean := by
    calc
      _ = ∫ ω, (μ[X | MeasurableSpace.comap Y inferInstance]) ω ∂μ :=
        integral_congr_ae (observedMean_ae_eq_condExp (hX.integrable (by norm_num)) hY)
      _ = _ := integral_condExp hY.comap_le
  refine ⟨hM, ?_⟩
  rw [variance_eq_integral (observedMean_measurable.comp hY).aemeasurable]
  change Var[X; μ] = (∫ ω, finiteGroupVariance μ X Y (Y ω) ∂μ) +
    (∫ ω, (m (Y ω) - ∫ x, m (Y x) ∂μ) ^ 2 ∂μ)
  rw [hM, variance_eq_integral hX.aemeasurable]
  exact (finiteGroup_prediction_risk hX hY (fun _ ↦ mean)).1

/-- The finite-valued hypothesis in the exercise implies the square-integrability
used by the loss, moments and optimization statements. -/
theorem finitePrediction_memLp (hX : Measurable X) (hRange : (Set.range X).Finite) :
    MemLp X 2 μ :=
  memLp_of_finite_range hX hRange

end MathLibrary.Probability.JointDistributions.Exercises
