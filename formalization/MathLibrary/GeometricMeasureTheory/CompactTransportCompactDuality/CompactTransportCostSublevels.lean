import MathLibrary.GeometricMeasureTheory.CompactPartialTransportAttainment.CompactPartialCouplingContinuousCost
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Sub

/-! # Compactness of bounded-cost partial plans with varying marginals -/

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {K : Type*} [MetricSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]

private abbrev PlanWithResiduals (K : Type*) [MeasurableSpace K] :=
  FiniteMeasure (K × K) × FiniteMeasure K × FiniteMeasure K

private def inputs (t : PlanWithResiduals K) : FiniteMeasure K × FiniteMeasure K :=
  (t.1.map Prod.fst + t.2.1, t.1.map Prod.snd + t.2.2)

private theorem continuous_inputs : Continuous (inputs : PlanWithResiduals K → _) :=
  (((FiniteMeasure.continuous_map continuous_fst).comp continuous_fst).add
    (continuous_fst.comp continuous_snd)).prodMk
    (((FiniteMeasure.continuous_map continuous_snd).comp continuous_fst).add
      (continuous_snd.comp continuous_snd))

private theorem continuous_planWithResiduals_cost (scale : ℝ) :
    Continuous (fun t : PlanWithResiduals K =>
      partialTransportCouplingCost scale (inputs t).1.toMeasure (inputs t).2.toMeasure t.1.toMeasure) := by
  have hMass : Continuous (fun m : FiniteMeasure K => (m : Measure K).real univ) :=
    NNReal.continuous_coe.comp FiniteMeasure.continuous_mass
  have hFirst : Continuous (fun t : PlanWithResiduals K => ((inputs t).1 : Measure K).real univ) :=
    hMass.comp (continuous_fst.comp continuous_inputs)
  have hSecond : Continuous (fun t : PlanWithResiduals K => ((inputs t).2 : Measure K).real univ) :=
    hMass.comp (continuous_snd.comp continuous_inputs)
  have hPlan : Continuous (fun t : PlanWithResiduals K => partialTransportCouplingCost scale 0 0 t.1.toMeasure) :=
    (continuous_partialTransportCouplingCost scale 0 0).comp continuous_fst
  convert (hFirst.add hSecond).add hPlan using 1
  ext t
  simp [partialTransportCouplingCost, Measure.real, sub_eq_add_neg, add_assoc]

/-- A weak limit of input measures admits a true partial plan of cost at
most `r` if the input masses are uniformly bounded and such a plan exists
eventually along the approximating inputs. -/
theorem exists_partial_transport_coupling_cost_le_of_tendsto
    {μ ν : FiniteMeasure K} {pos neg : ℕ → FiniteMeasure K}
    (hPos : Tendsto pos atTop (𝓝 μ)) (hNeg : Tendsto neg atTop (𝓝 ν))
    {A B : ℝ≥0} (hA : ∀ n, (pos n).mass ≤ A) (hB : ∀ n, (neg n).mass ≤ B)
    {scale r : ℝ}
    (hPlans : ∀ᶠ n in atTop, ∃ π : FiniteMeasure (K × K),
      IsPartialTransportCoupling (pos n).toMeasure (neg n).toMeasure π.toMeasure ∧
        partialTransportCouplingCost scale (pos n).toMeasure (neg n).toMeasure π.toMeasure ≤ r) :
    ∃ π : FiniteMeasure (K × K), IsPartialTransportCoupling μ.toMeasure ν.toMeasure π.toMeasure ∧
      partialTransportCouplingCost scale μ.toMeasure ν.toMeasure π.toMeasure ≤ r := by
  let region : Set (PlanWithResiduals K) :=
    {π | π.mass ≤ min A B} ×ˢ ({ρ | ρ.mass ≤ A} ×ˢ {σ | σ.mass ≤ B})
  let budget : Set (PlanWithResiduals K) :=
    {t | partialTransportCouplingCost scale (inputs t).1.toMeasure (inputs t).2.toMeasure t.1.toMeasure ≤ r}
  have hRegion : IsCompact region :=
    (isCompact_setOf_finiteMeasure_le_of_compactSpace (K × K) (min A B)).prod
      ((isCompact_setOf_finiteMeasure_le_of_compactSpace K A).prod
        (isCompact_setOf_finiteMeasure_le_of_compactSpace K B))
  have hBudget : IsClosed budget := isClosed_le (continuous_planWithResiduals_cost scale) continuous_const
  have hClosed : IsClosed (inputs '' (region ∩ budget)) :=
    ((hRegion.inter_right hBudget).image continuous_inputs).isClosed
  have hIn : ∀ᶠ n in atTop, (pos n, neg n) ∈ inputs '' (region ∩ budget) := by
    filter_upwards [hPlans] with n ⟨π, hπ, hCost⟩
    let ρ : FiniteMeasure K := ⟨(pos n : Measure K) - (π.map Prod.fst : Measure K), inferInstance⟩
    let σ : FiniteMeasure K := ⟨(neg n : Measure K) - (π.map Prod.snd : Measure K), inferInstance⟩
    have hρ : ρ.mass ≤ A := by
      refine le_trans (ENNReal.coe_le_coe.mp ?_) (hA n)
      rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
      exact Measure.sub_le univ
    have hσ : σ.mass ≤ B := by
      refine le_trans (ENNReal.coe_le_coe.mp ?_) (hB n)
      rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
      exact Measure.sub_le univ
    have hπBound : π.mass ≤ min A B := by
      refine (ENNReal.coe_le_coe.mp ?_).trans (min_le_min (hA n) (hB n))
      simpa only [ENNReal.coe_min, FiniteMeasure.ennreal_mass] using partial_transport_coupling_mass_le_min hπ
    have hInputs : inputs (π, ρ, σ) = (pos n, neg n) := by
      refine Prod.ext ?_ ?_
      · change π.map Prod.fst + ρ = pos n
        apply FiniteMeasure.toMeasure_injective
        rw [add_comm, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_map]
        exact Measure.sub_add_cancel_of_le hπ.1
      · change π.map Prod.snd + σ = neg n
        apply FiniteMeasure.toMeasure_injective
        rw [add_comm, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_map]
        exact Measure.sub_add_cancel_of_le hπ.2
    refine ⟨(π, ρ, σ), ⟨⟨hπBound, hρ, hσ⟩, ?_⟩, hInputs⟩
    change partialTransportCouplingCost scale (inputs (π, ρ, σ)).1.toMeasure (inputs (π, ρ, σ)).2.toMeasure π.toMeasure ≤ r
    simpa only [hInputs] using hCost
  obtain ⟨⟨π, ρ, σ⟩, ⟨_, hCost⟩, hInputs⟩ := hClosed.mem_of_tendsto (hPos.prodMk_nhds hNeg) hIn
  have hFeasible : IsPartialTransportCoupling (inputs (π, ρ, σ)).1.toMeasure (inputs (π, ρ, σ)).2.toMeasure π.toMeasure := by
    refine ⟨?_, ?_⟩
    · change (π : Measure (K × K)).map Prod.fst ≤ ((π.map Prod.fst + ρ : FiniteMeasure K) : Measure K)
      rw [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_map]
      exact Measure.le_add_right le_rfl
    · change (π : Measure (K × K)).map Prod.snd ≤ ((π.map Prod.snd + σ : FiniteMeasure K) : Measure K)
      rw [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_map]
      exact Measure.le_add_right le_rfl
  change partialTransportCouplingCost scale (inputs (π, ρ, σ)).1.toMeasure (inputs (π, ρ, σ)).2.toMeasure π.toMeasure ≤ r at hCost
  exact ⟨π, by simpa only [hInputs] using hFeasible, by simpa only [hInputs] using hCost⟩

end MathLibrary.GeometricMeasureTheory
