import MathLibrary.UncertaintyQuantification.OverlappingUniformWindows
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

theorem unitUniform_measure_ae_interior :
    ∀ᵐ u ∂unitUniformCDF.measure, u ∈ Ioo (0 : ℝ) 1 := by
  haveI : IsProbabilityMeasure unitUniformCDF.measure := ⟨by
    rw [StieltjesFunction.measure_univ _ unitUniformCDF_atBot unitUniformCDF_atTop, sub_zero, ENNReal.ofReal_one]⟩
  change Ioo (0 : ℝ) 1 ∈ ae unitUniformCDF.measure
  rw [mem_ae_iff_prob_eq_one measurableSet_Ioo, StieltjesFunction.measure_Ioo, unitUniformCDF_leftLim,
    unitUniformCDF_eq_on_unit le_rfl zero_le_one, unitUniformCDF_eq_on_unit zero_le_one le_rfl,
    sub_zero, ENNReal.ofReal_one]

theorem cdfLeftQuantile_monotoneOn_interior (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1)) :
    MonotoneOn (cdfLeftQuantile F) (Ioo 0 1) := by
  intro u hu v hv huv
  refine (cdfLeftQuantile_le_iff F hBot hTop hu.1 hu.2 _).2 (huv.trans ?_)
  exact (cdfLeftQuantile_le_iff F hBot hTop hv.1 hv.2 _).1 le_rfl

theorem cdfLeftQuantile_aemeasurable_unitUniform (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1)) :
    AEMeasurable (cdfLeftQuantile F) unitUniformCDF.measure := by
  have hMeasure := Measure.restrict_eq_self_of_ae_mem unitUniform_measure_ae_interior
  rw [← hMeasure]
  exact aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (cdfLeftQuantile_monotoneOn_interior F hBot hTop)

/-- The left generalized inverse sends the unit uniform law to any normalized real CDF. -/
theorem cdfLeftQuantile_map_unitUniform (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1)) :
    Measure.map (cdfLeftQuantile F) unitUniformCDF.measure = F.measure := by
  haveI : IsProbabilityMeasure unitUniformCDF.measure := ⟨by
    rw [StieltjesFunction.measure_univ _ unitUniformCDF_atBot unitUniformCDF_atTop, sub_zero, ENNReal.ofReal_one]⟩
  have hQ := cdfLeftQuantile_aemeasurable_unitUniform F hBot hTop
  haveI := Measure.isProbabilityMeasure_map hQ
  apply Measure.ext_of_Iic
  intro x
  have hEvents : (cdfLeftQuantile F ⁻¹' Iic x) =ᵐ[unitUniformCDF.measure] Iic (F x) := by
    filter_upwards [unitUniform_measure_ae_interior] with u hu
    exact propext (cdfLeftQuantile_le_iff F hBot hTop hu.1 hu.2 x)
  have hValue := cdf_unit_bounds F hBot hTop x
  rw [Measure.map_apply_of_aemeasurable hQ measurableSet_Iic, measure_congr hEvents,
    StieltjesFunction.measure_Iic _ unitUniformCDF_atBot, StieltjesFunction.measure_Iic _ hBot,
    sub_zero, sub_zero, unitUniformCDF_eq_on_unit hValue.1 hValue.2]

/-- Math Workspace anchor: h-2408d2e358033fb8

The joint-law identity in the proof of (20.3), preserving independence under inverse sampling. -/
theorem iid_cdfLeftQuantile_sampling {ι : Type*} [Fintype ι] (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1)) :
    (Measure.pi (fun _ : ι => unitUniformCDF.measure)).map (fun u i => cdfLeftQuantile F (u i)) =
      Measure.pi (fun _ : ι => F.measure) := by
  have hLaw := cdfLeftQuantile_map_unitUniform F hBot hTop
  haveI : IsProbabilityMeasure F.measure := ⟨by
    rw [StieltjesFunction.measure_univ _ hBot hTop, sub_zero, ENNReal.ofReal_one]⟩
  rw [Measure.pi_map_pi (μ := fun _ : ι => unitUniformCDF.measure) (f := fun _ => cdfLeftQuantile F)
    (hμ := fun _ => by
      change SigmaFinite (Measure.map (cdfLeftQuantile F) unitUniformCDF.measure)
      rw [hLaw]
      infer_instance) (fun _ => cdfLeftQuantile_aemeasurable_unitUniform F hBot hTop)]
  simp only [hLaw]

/-- The observed proportion of values at or below the threshold. -/
def inverseSamplingEmpiricalCDF {n : ℕ} (samples : Fin n → ℝ) (x : ℝ) : ℝ :=
  (∑ i, if samples i ≤ x then (1 : ℝ) else 0) / n

theorem inverseSamplingEmpiricalCDF_bounds {n : ℕ} (hn : 0 < n) (samples : Fin n → ℝ) (x : ℝ) :
    0 ≤ inverseSamplingEmpiricalCDF samples x ∧ inverseSamplingEmpiricalCDF samples x ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold inverseSamplingEmpiricalCDF
  refine ⟨div_nonneg (Finset.sum_nonneg ?_) hn'.le, (div_le_one hn').2 ?_⟩
  · intro i _
    split_ifs <;> norm_num
  · calc
      (∑ i : Fin n, if samples i ≤ x then (1 : ℝ) else 0) ≤ ∑ _ : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
      _ = (n : ℝ) := by simp

/-- Math Workspace anchor: h-6d4077cdcae57a16

Both pathwise empirical identities in the proof of (20.3). -/
theorem inverse_sample_empirical_comparison {n : ℕ} (hn : 0 < n) (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1))
    (samples : Fin n → ℝ) (hSamples : ∀ i, samples i ∈ Ioo (0 : ℝ) 1) :
    (∀ x : ℝ, inverseSamplingEmpiricalCDF (fun i => cdfLeftQuantile F (samples i)) x =
      inverseSamplingEmpiricalCDF samples (F x)) ∧
    sSup (range fun x => |inverseSamplingEmpiricalCDF (fun i => cdfLeftQuantile F (samples i)) x - F x|) ≤
      sSup ((fun u => |inverseSamplingEmpiricalCDF samples u - u|) '' Icc (0 : ℝ) 1) := by
  have hIdentity (x : ℝ) : inverseSamplingEmpiricalCDF (fun i => cdfLeftQuantile F (samples i)) x =
      inverseSamplingEmpiricalCDF samples (F x) := by
    unfold inverseSamplingEmpiricalCDF
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (if cdfLeftQuantile F (samples i) ≤ x then (1 : ℝ) else 0) = _
    simp only [cdfLeftQuantile_le_iff F hBot hTop (hSamples i).1 (hSamples i).2]
  refine ⟨hIdentity, csSup_le (range_nonempty _) ?_⟩
  have hBdd : BddAbove ((fun u => |inverseSamplingEmpiricalCDF samples u - u|) '' Icc (0 : ℝ) 1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨u, ⟨hu, hu₁⟩, rfl⟩
    obtain ⟨h₀, h₁⟩ := inverseSamplingEmpiricalCDF_bounds hn samples u
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rintro _ ⟨x, rfl⟩
  change |inverseSamplingEmpiricalCDF (fun i => cdfLeftQuantile F (samples i)) x - F x| ≤ _
  rw [hIdentity]
  exact le_csSup hBdd ⟨_, cdf_unit_bounds F hBot hTop x, rfl⟩

end

end MathLibrary.UncertaintyQuantification
