import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

open MeasureTheory
open scoped MeasureTheory ENNReal

namespace MathLibrary.Probability

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {X : Ω → ℝ} {Y : Ω → E}

/-- The measure on observations weighted by the positive part of a real readout. -/
noncomputable def observedPositiveWeight (μ : Measure Ω) (X : Ω → ℝ) (Y : Ω → E) :
    Measure E := (μ.withDensity fun ω => ENNReal.ofReal (X ω)).map Y

/-- The difference of the two density derivatives on the observation space. -/
noncomputable def observedMean (μ : Measure Ω) (X : Ω → ℝ) (Y : Ω → E) (y : E) : ℝ :=
  ((observedPositiveWeight μ X Y).rnDeriv (μ.map Y) y).toReal -
    ((observedPositiveWeight μ (-X) Y).rnDeriv (μ.map Y) y).toReal

theorem observedMean_measurable : Measurable (observedMean μ X Y) :=
  ((Measure.measurable_rnDeriv _ _).ennreal_toReal).sub
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal)

variable [IsFiniteMeasure μ]

/-- The positive weight on a measurable observation event is the corresponding set integral. -/
theorem observedPositiveWeight_real_apply (hX : Integrable X μ) (hY : Measurable Y)
    {B : Set E} (hB : MeasurableSet B) :
    (observedPositiveWeight μ X Y).real B = ∫ ω in Y ⁻¹' B, max (X ω) 0 ∂μ := by
  rw [observedPositiveWeight, measureReal_def, Measure.map_apply hY hB,
    withDensity_apply _ (hY hB)]
  have he (ω : Ω) : ENNReal.ofReal (X ω) = ENNReal.ofReal (max (X ω) 0) :=
    by simp
  simp_rw [he]
  have hp : Integrable (fun ω => max (X ω) 0) μ := hX.sup (integrable_const 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hp.integrableOn
    (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun _ => le_max_right _ _)

private theorem observedPositiveWeight_toReal_rnDeriv_map (hX : Integrable X μ) (hY : Measurable Y) :
    (fun ω => ((observedPositiveWeight μ X Y).rnDeriv (μ.map Y) (Y ω)).toReal) =ᵐ[μ]
      μ[(fun ω => max (X ω) 0) | MeasurableSpace.comap Y inferInstance] := by
  haveI : IsFiniteMeasure (μ.withDensity fun ω => ENNReal.ofReal (X ω)) :=
    isFiniteMeasure_withDensity_ofReal hX.2
  have hweight := toReal_rnDeriv_map
    (withDensity_absolutelyContinuous μ fun ω => ENNReal.ofReal (X ω)) hY
  refine hweight.trans (condExp_congr_ae ?_)
  have hderiv := Measure.rnDeriv_withDensity₀ μ hX.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  filter_upwards [hderiv] with ω hω
  rw [hω, ENNReal.toReal_ofReal']

/-- The mean defined on observations, pulled back along `Y`, is a version of `condExp`. -/
theorem observedMean_ae_eq_condExp (hX : Integrable X μ) (hY : Measurable Y) :
    (observedMean μ X Y ∘ Y) =ᵐ[μ] μ[X | MeasurableSpace.comap Y inferInstance] := by
  let positive := fun ω => max (X ω) 0
  let negative := fun ω => max (-X ω) 0
  have hp : Integrable positive μ := hX.sup (integrable_const 0)
  have hn : Integrable negative μ := hX.neg.sup (integrable_const 0)
  have hsub : positive - negative = X := by
    funext ω
    change max (X ω) 0 - max (-X ω) 0 = X ω
    rcases le_total (X ω) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  calc
    (observedMean μ X Y ∘ Y) =ᵐ[μ]
        μ[positive | MeasurableSpace.comap Y inferInstance] -
          μ[negative | MeasurableSpace.comap Y inferInstance] :=
      (observedPositiveWeight_toReal_rnDeriv_map hX hY).sub
        (observedPositiveWeight_toReal_rnDeriv_map hX.neg hY)
    _ =ᵐ[μ] μ[positive - negative | MeasurableSpace.comap Y inferInstance] := (condExp_sub hp hn _).symm
    _ =ᵐ[μ] μ[X | MeasurableSpace.comap Y inferInstance] := by rw [hsub]

/-- Observable versions that agree after pullback agree under the distribution of `Y`. -/
theorem observedMean_unique (hX : Integrable X μ) (hY : Measurable Y) {m : E → ℝ}
    (hm : Measurable m) (h : (m ∘ Y) =ᵐ[μ] μ[X | MeasurableSpace.comap Y inferInstance]) :
    m =ᵐ[μ.map Y] observedMean μ X Y :=
  (ae_map_iff hY.aemeasurable (measurableSet_eq_fun hm observedMean_measurable)).mpr
    (h.trans (observedMean_ae_eq_condExp hX hY).symm)

/-- Positive observation mass fixes the value of every measurable version at that observation. -/
theorem observedMean_at_atom [MeasurableSingletonClass E] (hX : Integrable X μ) (hY : Measurable Y)
    {y : E} (hy : (μ.map Y) {y} ≠ 0) {m : E → ℝ} (hm : Measurable m)
    (h : (m ∘ Y) =ᵐ[μ] μ[X | MeasurableSpace.comap Y inferInstance]) :
    m y = (∫ ω in Y ⁻¹' {y}, X ω ∂μ) / (μ.map Y).real {y} := by
  have hB : MeasurableSet ({y} : Set E) := measurableSet_singleton _
  have hpre : MeasurableSet[MeasurableSpace.comap Y inferInstance] (Y ⁻¹' {y}) := ⟨{y}, hB, rfl⟩
  have hn : (μ.map Y).real {y} ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hy
  apply (eq_div_iff hn).2
  calc
    m y * (μ.map Y).real {y} = ∫ z in {y}, m z ∂(μ.map Y) := by
      rw [integral_singleton, smul_eq_mul, mul_comm]
    _ = ∫ ω in Y ⁻¹' {y}, m (Y ω) ∂μ :=
      setIntegral_map hB hm.aestronglyMeasurable hY.aemeasurable
    _ = ∫ ω in Y ⁻¹' {y}, (μ[X | MeasurableSpace.comap Y inferInstance]) ω ∂μ :=
      integral_congr_ae (ae_restrict_of_ae h)
    _ = ∫ ω in Y ⁻¹' {y}, X ω ∂μ := setIntegral_condExp hY.comap_le hX hpre

omit [IsFiniteMeasure μ] in
/-- At a null observation singleton the value can be changed while preserving the version. -/
theorem observedMean_at_null_atom [MeasurableSingletonClass E] (hY : Measurable Y)
    {y : E} (hy : (μ.map Y) {y} = 0) {m : E → ℝ} (hm : Measurable m)
    (h : (m ∘ Y) =ᵐ[μ] μ[X | MeasurableSpace.comap Y inferInstance]) (v : ℝ) :
    ∃ m' : E → ℝ, Measurable m' ∧ m' y = v ∧ (∀ z ≠ y, m' z = m z) ∧
      (m' ∘ Y) =ᵐ[μ] μ[X | MeasurableSpace.comap Y inferInstance] := by
  classical
  let m' := ({y} : Set E).piecewise (fun _ => v) m
  have hne : ∀ᵐ z ∂μ.map Y, z ∉ ({y} : Set E) := ae_iff.mpr (by simpa only [not_not] using hy)
  have he : m' =ᵐ[μ.map Y] m := by
    filter_upwards [hne] with z hz
    have hzy : z ≠ y := by simpa only [Set.mem_singleton_iff] using hz
    simp [m', hzy]
  have hcomp : (m' ∘ Y) =ᵐ[μ] (m ∘ Y) := ae_of_ae_map hY.aemeasurable he
  exact ⟨m', measurable_const.piecewise (measurableSet_singleton _) hm, by simp [m'],
    fun z hz => by simp [m', hz], hcomp.trans h⟩

end MathLibrary.Probability
