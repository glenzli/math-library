import MathLibrary.Probability.DiscreteDistributions.ChapterThreeExercises
import Mathlib.Analysis.PSeries
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Extended expectation for countable discrete models

Each signed contribution uses a nonnegative integral. An explicit optional value
records the domain of their difference, and the two-sided harmonic example lies
outside that domain.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace MathLibrary.Probability.DiscreteDistributions

/-- The nonnegative contribution of the positive part of a real variable. -/
noncomputable def positivePartIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ

/-- The extended expectation, with no value when both contributions are infinite. -/
noncomputable def extendedExpectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) : Option EReal := by
  classical
  exact if positivePartIntegral μ X = ⊤ ∧ positivePartIntegral μ (-X) = ⊤ then
    none
  else
    some ((positivePartIntegral μ X : EReal) - (positivePartIntegral μ (-X) : EReal))

/-- Absolute integrability holds exactly when the two nonnegative contributions are finite. -/
theorem finite_parts_iff_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) :
    (positivePartIntegral μ X ≠ ⊤ ∧ positivePartIntegral μ (-X) ≠ ⊤) ↔ Integrable X μ := by
  have hPoint (ω : Ω) : ENNReal.ofReal ‖X ω‖ =
      ENNReal.ofReal (X ω) + ENNReal.ofReal (-X ω) := by
    rcases le_total (X ω) 0 with hm | hp
    · rw [Real.norm_of_nonpos hm, ENNReal.ofReal_of_nonpos hm, zero_add]
    · rw [Real.norm_of_nonneg hp, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hp), add_zero]
  have hNorm : (∫⁻ ω, ENNReal.ofReal ‖X ω‖ ∂μ) =
      positivePartIntegral μ X + positivePartIntegral μ (-X) := by
    simp_rw [hPoint, positivePartIntegral]
    exact lintegral_add_left' hX.aemeasurable.ennreal_ofReal _
  simp only [Integrable, hX, true_and, hasFiniteIntegral_iff_norm, hNorm]
  rw [lt_top_iff_ne_top, ENNReal.add_ne_top]

/-- For a countable PMF, absolute integrability is precisely finiteness of the absolute weighted sum. -/
theorem pmf_absolute_sum_finite_iff_integrable {Ω : Type*} [Countable Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (ν : PMF Ω) (X : Ω → ℝ) :
    (∑' x, ENNReal.ofReal |X x| * ν x) ≠ ⊤ ↔ Integrable X ν.toMeasure := by
  have hX : AEStronglyMeasurable X ν.toMeasure := .of_discrete
  simp only [Integrable, hX, true_and, hasFiniteIntegral_iff_norm, Real.norm_eq_abs]
  rw [lintegral_countable', lt_top_iff_ne_top]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- On integrable variables the extended value agrees with the ordinary integral. -/
theorem extendedExpectation_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Ω → ℝ} (hX : Integrable X μ) :
    extendedExpectation μ X = some (((∫ ω, X ω ∂μ) : ℝ) : EReal) := by
  obtain ⟨hp, hn⟩ := (finite_parts_iff_integrable μ hX.aestronglyMeasurable).mpr hX
  rw [extendedExpectation, if_neg (fun h ↦ hp h.1),
    ← EReal.coe_ennreal_toReal hp, ← EReal.coe_ennreal_toReal hn, ← EReal.coe_sub]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hX]
  rfl

/-- Exactly one divergent contribution gives the corresponding infinity; two give no value. -/
theorem extendedExpectation_infinite_cases {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) :
    (positivePartIntegral μ X = ⊤ → positivePartIntegral μ (-X) ≠ ⊤ →
      extendedExpectation μ X = some ⊤) ∧
      (positivePartIntegral μ X ≠ ⊤ → positivePartIntegral μ (-X) = ⊤ →
        extendedExpectation μ X = some ⊥) ∧
      (positivePartIntegral μ X = ⊤ → positivePartIntegral μ (-X) = ⊤ →
        extendedExpectation μ X = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp hn
    rw [extendedExpectation, if_neg (fun h ↦ hn h.2), hp, EReal.coe_ennreal_top,
      ← EReal.coe_ennreal_toReal hn, EReal.top_sub_coe]
  · intro hp hn
    rw [extendedExpectation, if_neg (fun h ↦ hp h.1), hn, EReal.coe_ennreal_top, EReal.sub_top]
  · intro hp hn
    simp [extendedExpectation, hp, hn]


/-- For an almost surely nonnegative variable the extended value is its nonnegative integral. -/
theorem extendedExpectation_nonnegative_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Ω → ℝ} (hX : 0 ≤ᵐ[μ] X) :
    extendedExpectation μ X = some (positivePartIntegral μ X : EReal) := by
  have hNeg : positivePartIntegral μ (-X) = 0 := by
    rw [positivePartIntegral, ← lintegral_zero (μ := μ)]
    apply lintegral_congr_ae
    filter_upwards [hX] with x hx
    exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx)
  simp [extendedExpectation, hNeg]

/-- An infinite type cannot carry a probability mass function with equal point weights. -/
theorem infinite_pmf_has_no_equal_weights {Ω : Type*} [Infinite Ω] (ν : PMF Ω) (c : ℝ≥0∞) :
    ¬ ∀ ω, ν ω = c := by
  intro h
  have hMass := ν.tsum_coe
  simp_rw [h] at hMass
  by_cases hc : c = 0
  · simp [hc] at hMass
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero hc] at hMass
    simp at hMass

/-- In the opening game, a success on the third trial has the stated probability. -/
theorem third_trial_game_mass :
    let p : ℝ := 1 / 3
    ((geometricMeasure (p := p) (by norm_num [p]) (by norm_num [p])).map Nat.succ).real {3} =
      4 / 27 := by
  have h := (geometric_waiting_mass (p := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).2 2
  norm_num at h
  exact h

/-- The mass separately assigned to each sign at absolute value `n + 1`. -/
noncomputable def symmetricTailWeight (n : ℕ) : ℝ :=
  1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))

private theorem symmetricTailWeight_nonneg (n : ℕ) : 0 ≤ symmetricTailWeight n := by
  unfold symmetricTailWeight
  positivity

private theorem symmetricTail_oneSign_total :
    (∑' n : ℕ, ENNReal.ofReal (symmetricTailWeight n)) = ENNReal.ofReal (1 / 2 : ℝ) := by
  have hMean := threeFactorWaitingLaw_mean
  have hMoment := ofReal_integral_eq_lintegral_ofReal hMean.1
    (ae_of_all threeFactorWaitingLaw (fun k : ℕ ↦ Nat.cast_nonneg k))
  rw [hMean.2] at hMoment
  simp only [ENNReal.ofReal_natCast, nat_lintegral_eq_tsum_strict_tail] at hMoment
  have hTerm (n : ℕ) :
      ENNReal.ofReal (symmetricTailWeight n) =
        threeFactorWaitingLaw {k | n < k} * ENNReal.ofReal (1 / 4 : ℝ) := by
    have hTail := threeFactorWaitingLaw_tail n
    have hfinite : threeFactorWaitingLaw {k | n < k} ≠ ⊤ := by
      intro h
      rw [measureReal_def, h, ENNReal.toReal_top] at hTail
      have hp : 0 < 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by positivity
      linarith
    rw [← ENNReal.ofReal_toReal hfinite, ← measureReal_def, hTail,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [symmetricTailWeight, div_eq_mul_inv, mul_inv]
    ring
  simp_rw [hTerm]
  rw [ENNReal.tsum_mul_right, ← hMoment, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private noncomputable def symmetricTailPMF : PMF (Bool × ℕ) := by
  refine ⟨fun w ↦ ENNReal.ofReal (symmetricTailWeight w.2), ?_⟩
  have h : (∑' w : Bool × ℕ, ENNReal.ofReal (symmetricTailWeight w.2)) = 1 := by
    rw [ENNReal.tsum_prod', tsum_fintype]
    simp only [symmetricTail_oneSign_total, Fintype.sum_bool]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  exact h ▸ ENNReal.summable.hasSum

/-- The probability measure on sign and positive magnitude indices. -/
noncomputable def symmetricTailLaw : Measure (Bool × ℕ) := symmetricTailPMF.toMeasure

instance symmetricTailLaw_isProbabilityMeasure : IsProbabilityMeasure symmetricTailLaw :=
  PMF.toMeasure.isProbabilityMeasure symmetricTailPMF

/-- A record with magnitude index `n` gives one of the two signed values `±(n+1)`. -/
noncomputable def symmetricTailValue (w : Bool × ℕ) : ℝ :=
  if w.1 then (w.2 : ℝ) + 1 else -((w.2 : ℝ) + 1)

/-- The prescribed weight is the probability of either signed record. -/
theorem symmetricTail_point (b : Bool) (n : ℕ) :
    symmetricTailLaw.real {(b, n)} = symmetricTailWeight n := by
  rw [measureReal_def, symmetricTailLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (symmetricTailWeight_nonneg n)

private theorem symmetricTailValue_injective : Function.Injective symmetricTailValue := by
  rintro ⟨b, n⟩ ⟨d, m⟩ h
  cases b <;> cases d
  all_goals
    simp only [symmetricTailValue, Bool.false_eq_true, if_false, if_true] at h
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    first
    | linarith
    | have he : (n : ℝ) = m := by linarith
      have hnm : n = m := by exact_mod_cast he
      subst m
      rfl

/-- Each signed real outcome has the specified atom mass. -/
theorem symmetricTail_value_atom (b : Bool) (n : ℕ) :
    symmetricTailLaw.real {w | symmetricTailValue w = symmetricTailValue (b,n)} =
      symmetricTailWeight n := by
  have hset : {w | symmetricTailValue w = symmetricTailValue (b,n)} = {(b,n)} := by
    ext w
    exact ⟨fun h ↦ symmetricTailValue_injective h, fun h ↦ congrArg symmetricTailValue h⟩
  rw [hset, symmetricTail_point]

/-- The ordinary weighted contributions cancel if one pairs the two records of each magnitude. -/
theorem symmetricTail_pair_cancel (n : ℕ) :
    symmetricTailValue (true, n) * symmetricTailLaw.real {(true, n)} +
      symmetricTailValue (false, n) * symmetricTailLaw.real {(false, n)} = 0 := by
  simp [symmetricTailValue, symmetricTail_point]
  ring

private noncomputable def halfHarmonic (n : ℕ) : ℝ := 1 / (2 * ((n : ℝ) + 2))

private theorem halfHarmonic_tsum : (∑' n : ℕ, ENNReal.ofReal (halfHarmonic n)) = ⊤ := by
  by_contra h
  have hn : Summable (fun n ↦ Real.toNNReal (halfHarmonic n)) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp h
  have hr : Summable halfHarmonic := by
    have h' := NNReal.summable_coe.mpr hn
    have he (n : ℕ) : (Real.toNNReal (halfHarmonic n) : ℝ) = halfHarmonic n :=
      Real.coe_toNNReal _ (by unfold halfHarmonic; positivity)
    simpa only [he] using h'
  have hShift : Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ)) := by
    convert hr.mul_left 2 using 1
    funext n
    dsimp [halfHarmonic]
    push_cast
    have hn' : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp hShift)

private theorem symmetricTail_signed_lintegral (sign : Bool) :
    (∫⁻ w, ENNReal.ofReal (if sign then symmetricTailValue w else -symmetricTailValue w)
      ∂symmetricTailLaw) = ⊤ := by
  have hw (b : Bool) (n : ℕ) :
      ENNReal.ofReal (if sign then symmetricTailValue (b,n) else -symmetricTailValue (b,n)) *
        symmetricTailLaw {(b,n)} = if b = sign then ENNReal.ofReal (halfHarmonic n) else 0 := by
    rw [symmetricTailLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change ENNReal.ofReal (if sign then symmetricTailValue (b,n) else -symmetricTailValue (b,n)) *
      ENNReal.ofReal (symmetricTailWeight n) = _
    have hZero : ENNReal.ofReal (-((n : ℝ) + 1)) = 0 :=
      ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (by positivity))
    have hNonzero : ENNReal.ofReal ((n : ℝ) + 1) * ENNReal.ofReal (symmetricTailWeight n) =
        ENNReal.ofReal (halfHarmonic n) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [symmetricTailWeight, halfHarmonic]
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    cases b <;> cases sign <;>
      simp only [symmetricTailValue, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true,
        neg_neg, hZero, zero_mul, hNonzero]
  rw [lintegral_countable', ENNReal.tsum_prod']
  simp_rw [hw]
  rw [tsum_fintype]
  cases sign <;> simp [halfHarmonic_tsum]

/-- The symmetric example has two infinite contributions and no extended expectation. -/
theorem symmetricTail_expectation_undefined :
    positivePartIntegral symmetricTailLaw symmetricTailValue = ⊤ ∧
      positivePartIntegral symmetricTailLaw (-symmetricTailValue) = ⊤ ∧
      extendedExpectation symmetricTailLaw symmetricTailValue = none ∧
      ¬ Integrable symmetricTailValue symmetricTailLaw := by
  have hp : positivePartIntegral symmetricTailLaw symmetricTailValue = ⊤ := by
    simpa [positivePartIntegral] using symmetricTail_signed_lintegral true
  have hn : positivePartIntegral symmetricTailLaw (-symmetricTailValue) = ⊤ := by
    simpa [positivePartIntegral] using symmetricTail_signed_lintegral false
  refine ⟨hp, hn, (extendedExpectation_infinite_cases symmetricTailLaw symmetricTailValue).2.2 hp hn,
    fun hi ↦ ?_⟩
  exact ((finite_parts_iff_integrable symmetricTailLaw hi.aestronglyMeasurable).mpr hi).1 hp

end MathLibrary.Probability.DiscreteDistributions
