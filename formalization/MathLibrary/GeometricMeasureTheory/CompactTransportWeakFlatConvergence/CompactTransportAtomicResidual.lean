import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportFlatUpper

/-! # A flat bound for changes in a finite set of atomic weights -/

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {I K J : Type*} [Fintype I] [MeasurableSpace K] [MeasurableSpace J]

/-- A finite weighted sum of Dirac measures. Indices may name the same point. -/
def compactTransportAtomicMeasure (p : I → K) (a : I → ℝ≥0) : Measure K :=
  ∑ i, a i • Measure.dirac (p i)

instance (p : I → K) (a : I → ℝ≥0) : IsFiniteMeasure (compactTransportAtomicMeasure p a) := by
  unfold compactTransportAtomicMeasure
  infer_instance

/-- The real mass of the atomic measure is the sum of all its weights. -/
theorem compact_transport_atomic_measure_mass (p : I → K) (a : I → ℝ≥0) :
    (compactTransportAtomicMeasure p a).real univ = ∑ i, (a i : ℝ) := by
  have hMass : compactTransportAtomicMeasure p a univ = ∑ i, (a i : ℝ≥0∞) := by
    simp [compactTransportAtomicMeasure, Measure.finset_sum_apply, ENNReal.smul_def]
  change (compactTransportAtomicMeasure p a univ).toReal = _
  rw [hMass, ENNReal.toReal_sum]
  · simp
  · simp

private theorem transport_atomic_measure_map (p : I → K) (a : I → ℝ≥0)
    {f : K → J} (hf : Measurable f) :
    (compactTransportAtomicMeasure p a).map f = compactTransportAtomicMeasure (f ∘ p) a := by
  unfold compactTransportAtomicMeasure
  rw [← Measure.mapₗ_apply_of_measurable hf, map_sum]
  simp only [Measure.mapₗ_apply_of_measurable hf, Measure.map_smul, Measure.map_dirac' hf,
    Function.comp_apply]

private theorem transport_atomic_measure_mono (p : I → K) {a b : I → ℝ≥0}
    (h : ∀ i, a i ≤ b i) :
    compactTransportAtomicMeasure p a ≤ compactTransportAtomicMeasure p b := by
  unfold compactTransportAtomicMeasure
  refine Finset.sum_le_sum fun i _ => ?_
  intro s
  change (a i : ℝ≥0∞) * Measure.dirac (p i) s ≤ (b i : ℝ≥0∞) * Measure.dirac (p i) s
  exact mul_le_mul_left (ENNReal.coe_le_coe.mpr (h i)) _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- Changing only the weights of a finite atomic measure costs at most
the sum of the absolute changes. The matching plan keeps the common weight
at each index on the diagonal. -/
theorem euclidean_scaled_flat_norm_le_atomic_residual (hs : IsCompact s)
    (p : I → s) (a b : I → ℝ≥0) {scale : ℝ} (hscale : 0 ≤ scale) :
    euclideanScaledFlatNorm scale
      (compactTransportMeasureCurrent (compactTransportAtomicMeasure p a) -
        compactTransportMeasureCurrent (compactTransportAtomicMeasure p b)) ≤
      ENNReal.ofReal (∑ i, |(a i : ℝ) - (b i : ℝ)|) := by
  let c (i : I) := min (a i) (b i)
  let π := compactTransportAtomicMeasure (fun i => (p i, p i)) c
  have hLeft : π.map Prod.fst = compactTransportAtomicMeasure p c := by
    simp only [π, transport_atomic_measure_map _ _ measurable_fst]
    rfl
  have hRight : π.map Prod.snd = compactTransportAtomicMeasure p c := by
    simp only [π, transport_atomic_measure_map _ _ measurable_snd]
    rfl
  have hPlan : IsPartialTransportCoupling
      (compactTransportAtomicMeasure p a) (compactTransportAtomicMeasure p b) π := by
    unfold IsPartialTransportCoupling
    rw [hLeft, hRight]
    exact ⟨transport_atomic_measure_mono p (fun _ => min_le_left _ _),
      transport_atomic_measure_mono p (fun _ => min_le_right _ _)⟩
  have hDistance : (∫ z, dist z.1 z.2 ∂π) = 0 := by
    change (∫ z : s × s, dist z.1 z.2 ∂(∑ i, c i • Measure.dirac (p i, p i))) = 0
    rw [integral_finset_sum_measure]
    · simp
    · intro i _
      have h : Integrable (fun z : s × s => dist z.1 z.2) (Measure.dirac (p i, p i)) :=
        integrable_dirac (by simp)
      exact h.smul_measure_nnreal
  have hCost : partialTransportCouplingCost scale
      (compactTransportAtomicMeasure p a) (compactTransportAtomicMeasure p b) π =
      ∑ i, |(a i : ℝ) - (b i : ℝ)| := by
    rw [partialTransportCouplingCost, hDistance, mul_zero, add_zero]
    simp only [π, compact_transport_atomic_measure_mass]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (a i : ℝ) + (b i : ℝ) - 2 * ((min (a i) (b i) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_min]
    rcases le_total (a i : ℝ) (b i : ℝ) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hUpper := euclidean_scaled_flat_norm_le_partial_transport_coupling_cost
    hs (compactTransportAtomicMeasure p a) (compactTransportAtomicMeasure p b) π hPlan hscale
  rwa [hCost] at hUpper

end MathLibrary.GeometricMeasureTheory
