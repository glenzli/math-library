import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportFlatUpper
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Transport to atoms using continuous partition weights -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

section Measures

variable {K I : Type*} [Fintype I] [TopologicalSpace K] [MeasurableSpace K]

/-- The mass assigned to each atom is the integral of its weight against the source measure. -/
def compactTransportWeightedAtomicMeasure (μ : Measure K) (p : I → K) (w : I → C(K, ℝ)) :
    Measure K :=
  ∑ i, (Real.toNNReal (∫ x, w i x ∂μ)) • Measure.dirac (p i)

instance (μ : Measure K) (p : I → K) (w : I → C(K, ℝ)) :
    IsFiniteMeasure (compactTransportWeightedAtomicMeasure μ p w) := by
  unfold compactTransportWeightedAtomicMeasure
  infer_instance

/-- The plan splits each input point by its weights and sends each portion to its labelled atom. -/
def compactTransportWeightedPlan (μ : Measure K) (p : I → K) (w : I → C(K, ℝ)) :
    Measure (K × K) :=
  ∑ i, (μ.withDensity (fun x => ENNReal.ofReal (w i x))).map (fun x => (x, p i))

variable [BorelSpace K]

/-- A nonnegative partition of unity makes the first marginal the entire input measure. -/
theorem compact_transport_weighted_plan_map_fst (μ : Measure K) (p : I → K) (w : I → C(K, ℝ))
    (hNonneg : ∀ i x, 0 ≤ w i x) (hPartition : ∀ x, ∑ i, w i x = 1) :
    (compactTransportWeightedPlan μ p w).map Prod.fst = μ := by
  have hTerm (i : I) :
      ((μ.withDensity (fun x => ENNReal.ofReal (w i x))).map (fun x => (x, p i))).map Prod.fst =
        μ.withDensity (fun x => ENNReal.ofReal (w i x)) := by
    have hGraph : Measurable (fun x : K => (x, p i)) := measurable_id.prodMk measurable_const
    rw [Measure.map_map measurable_fst hGraph]
    exact Measure.map_id
  have hMeas (i : I) : Measurable (fun x => ENNReal.ofReal (w i x)) :=
    (w i).continuous.measurable.ennreal_ofReal
  have hDensity : (∑' i, fun x => ENNReal.ofReal (w i x)) = (1 : K → ℝ≥0∞) := by
    funext x
    simp only [tsum_fintype, Finset.sum_apply, Pi.one_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hNonneg i x), hPartition x, ENNReal.ofReal_one]
  rw [compactTransportWeightedPlan, ← Measure.sum_fintype, Measure.map_sum measurable_fst.aemeasurable]
  simp_rw [hTerm]
  rw [← withDensity_tsum hMeas, hDensity, withDensity_one]

/-- The second marginal is the actual atomic measure of the integrated weights. -/
theorem compact_transport_weighted_plan_map_snd [T2Space K] [CompactSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] (p : I → K) (w : I → C(K, ℝ))
    (hNonneg : ∀ i x, 0 ≤ w i x) :
    (compactTransportWeightedPlan μ p w).map Prod.snd = compactTransportWeightedAtomicMeasure μ p w := by
  rw [compactTransportWeightedPlan, ← Measure.sum_fintype, Measure.map_sum measurable_snd.aemeasurable,
    Measure.sum_fintype, compactTransportWeightedAtomicMeasure]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hWeight : Integrable (w i) μ := by
    simpa only [integrableOn_univ] using (w i).continuous.continuousOn.integrableOn_compact
      (μ := μ) (isCompact_univ : IsCompact (univ : Set K))
  have hGraph : Measurable (fun x : K => (x, p i)) := measurable_id.prodMk measurable_const
  rw [Measure.map_map measurable_snd hGraph,
    show Prod.snd ∘ (fun x : K => (x, p i)) = (fun _ => p i) from rfl, Measure.map_const,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hWeight (Eventually.of_forall (hNonneg i))]
  rfl

end Measures

section Distance

variable {K I : Type*} [Fintype I] [MetricSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Almost every pair of the plan moves through distance at most `ε`. -/
theorem compact_transport_weighted_plan_ae_dist_le [CompactSpace K] (μ : Measure K) (p : I → K) (w : I → C(K, ℝ))
    {ε : ℝ} (hMove : ∀ i x, w i x ≠ 0 → dist x (p i) ≤ ε) :
    ∀ᵐ z ∂compactTransportWeightedPlan μ p w, dist z.1 z.2 ≤ ε := by
  rw [compactTransportWeightedPlan, ← Measure.sum_fintype, Measure.ae_sum_iff]
  intro i
  have hGraph : Measurable (fun x : K => (x, p i)) := measurable_id.prodMk measurable_const
  rw [ae_map_iff hGraph.aemeasurable (measurableSet_le
    (continuous_fst.dist continuous_snd).measurable measurable_const)]
  rw [ae_withDensity_iff (w i).continuous.measurable.ennreal_ofReal]
  exact Eventually.of_forall fun x hx => hMove i x fun hz => hx (by simp [hz])

/-- The total distance is bounded by the radius of a move times all the source mass. -/
theorem compact_transport_weighted_plan_integral_dist_le [CompactSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] (p : I → K) (w : I → C(K, ℝ))
    (hNonneg : ∀ i x, 0 ≤ w i x) (hPartition : ∀ x, ∑ i, w i x = 1)
    {ε : ℝ} (hMove : ∀ i x, w i x ≠ 0 → dist x (p i) ≤ ε) :
    (∫ z, dist z.1 z.2 ∂compactTransportWeightedPlan μ p w) ≤ ε * μ.real univ := by
  let π := compactTransportWeightedPlan μ p w
  have hMass : π univ = μ univ := by
    have h := congrArg (fun ρ : Measure K => ρ univ)
      (compact_transport_weighted_plan_map_fst μ p w hNonneg hPartition)
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] using h
  letI : IsFiniteMeasure π := ⟨by rw [hMass]; exact measure_lt_top μ univ⟩
  have hIntegrable : Integrable (fun z => dist z.1 z.2) π := by
    have hContinuous : Continuous (fun z : K × K => dist z.1 z.2) :=
      continuous_fst.dist continuous_snd
    simpa only [integrableOn_univ] using hContinuous.continuousOn.integrableOn_compact
      (μ := π) (isCompact_univ : IsCompact (univ : Set (K × K)))
  calc
    _ ≤ ∫ _ : K × K, ε ∂π := integral_mono_ae hIntegrable (integrable_const ε)
      (compact_transport_weighted_plan_ae_dist_le μ p w hMove)
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]; simp only [Measure.real, hMass]

end Distance

variable {E I : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- Soft quantization on the compact carrier changes its ambient zero-current by at most
the scale times the maximal move distance times the original mass. -/
theorem euclidean_scaled_flat_norm_le_weighted_quantization (hs : IsCompact s)
    (μ : Measure s) [IsFiniteMeasure μ] (p : I → s) (w : I → C(s, ℝ))
    (hNonneg : ∀ i x, 0 ≤ w i x) (hPartition : ∀ x, ∑ i, w i x = 1)
    {scale ε : ℝ} (hscale : 0 ≤ scale) (hMove : ∀ i x, w i x ≠ 0 → dist x (p i) ≤ ε) :
    euclideanScaledFlatNorm scale
      (compactTransportMeasureCurrent μ -
        compactTransportMeasureCurrent (compactTransportWeightedAtomicMeasure μ p w)) ≤
      ENNReal.ofReal (scale * ε * μ.real univ) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let π := compactTransportWeightedPlan μ p w
  let ν := compactTransportWeightedAtomicMeasure μ p w
  have hFirst : π.map Prod.fst = μ := compact_transport_weighted_plan_map_fst μ p w hNonneg hPartition
  have hSecond : π.map Prod.snd = ν := compact_transport_weighted_plan_map_snd μ p w hNonneg
  have hπMass : π.real univ = μ.real univ := by
    have h := congrArg (fun ρ : Measure s => ρ univ) hFirst
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, Measure.real] using
      congrArg ENNReal.toReal h
  have hνMass : ν.real univ = π.real univ := by
    have h := congrArg (fun ρ : Measure s => ρ univ) hSecond.symm
    simpa only [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, Measure.real] using
      congrArg ENNReal.toReal h
  have hCost : partialTransportCouplingCost scale μ ν π =
      scale * ∫ z, dist z.1 z.2 ∂π := by
    rw [partialTransportCouplingCost, hνMass, hπMass]
    ring
  have hUpper := euclidean_scaled_flat_norm_le_partial_transport_coupling_cost hs μ ν π
    (⟨hFirst.le, hSecond.le⟩ : IsPartialTransportCoupling μ ν π) hscale
  rw [hCost] at hUpper
  have hDistance := compact_transport_weighted_plan_integral_dist_le μ p w hNonneg hPartition hMove
  exact hUpper.trans (ENNReal.ofReal_le_ofReal (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hDistance hscale))

end MathLibrary.GeometricMeasureTheory
