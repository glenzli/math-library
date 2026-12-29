import MathLibrary.GeometricMeasureTheory.CompactTransportFlatQuantization.CompactTransportFiniteQuantization
import MathLibrary.GeometricMeasureTheory.CompactTransportFlatQuantization.CompactTransportFlatNormAlgebra
import MathLibrary.GeometricMeasureTheory.CompactTransportFlatQuantization.CompactTransportSmallMove

/-! # Representative-point changes of the Euclidean flat norm -/

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

private theorem flat_measure_difference_ne_top (hs : IsCompact s)
    (μ ν : Measure s) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {scale : ℝ} (hscale : 0 ≤ scale) :
    euclideanScaledFlatNorm scale
      (compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν) ≠ ⊤ :=
  ((euclidean_scaled_flat_norm_le_partial_transport_coupling_cost hs μ ν 0
    (zero_is_partial_transport_coupling μ ν) hscale).trans_lt ENNReal.ofReal_lt_top).ne

/-- Actual representative-point changes have the bounded transportation error
in (35.3), with the same ambient flat norm on all three zero-currents. -/
theorem compact_transport_flat_quantization_bound (hs : IsCompact s)
    (μ ν : Measure s) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {q : s → s} (hq : Measurable q)
    {scale ε : ℝ} (hscale : 0 ≤ scale) (hε : 0 ≤ ε) (hmove : ∀ x, dist x (q x) ≤ ε) :
    let T := compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν
    let U := compactTransportMeasureCurrent (μ.map q) - compactTransportMeasureCurrent (ν.map q)
    |(euclideanScaledFlatNorm scale T).toReal - (euclideanScaledFlatNorm scale U).toReal| ≤
        (euclideanScaledFlatNorm scale (T - U)).toReal ∧
      (euclideanScaledFlatNorm scale (T - U)).toReal ≤ scale * ε * (μ.real univ + ν.real univ) := by
  dsimp only
  let T := compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν
  let U := compactTransportMeasureCurrent (μ.map q) - compactTransportMeasureCurrent (ν.map q)
  let F : EuclideanZeroCurrent E → ℝ≥0∞ := euclideanScaledFlatNorm scale
  change |(F T).toReal - (F U).toReal| ≤ (F (T - U)).toReal ∧
    (F (T - U)).toReal ≤ scale * ε * (μ.real univ + ν.real univ)
  let Dμ := compactTransportMeasureCurrent μ - compactTransportMeasureCurrent (μ.map q)
  let Dν := compactTransportMeasureCurrent ν - compactTransportMeasureCurrent (ν.map q)
  have hsplit : T - U = Dμ + -Dν := by dsimp [T, U, Dμ, Dν]; abel
  have hμPos : 0 ≤ scale * ε * μ.real univ :=
    mul_nonneg (mul_nonneg hscale hε) ENNReal.toReal_nonneg
  have hνPos : 0 ≤ scale * ε * ν.real univ :=
    mul_nonneg (mul_nonneg hscale hε) ENNReal.toReal_nonneg
  have hD : F (T - U) ≤ ENNReal.ofReal (scale * ε * (μ.real univ + ν.real univ)) := by
    rw [hsplit]
    calc
      _ ≤ F Dμ + F (-Dν) := euclidean_scaled_flat_norm_add_le scale Dμ (-Dν)
      _ = F Dμ + F Dν := by rw [show F (-Dν) = F Dν from euclidean_scaled_flat_norm_neg scale Dν]
      _ ≤ ENNReal.ofReal (scale * ε * μ.real univ) + ENNReal.ofReal (scale * ε * ν.real univ) :=
        add_le_add (euclidean_scaled_flat_norm_le_small_move hs μ hq hscale hε hmove)
          (euclidean_scaled_flat_norm_le_small_move hs ν hq hscale hε hmove)
      _ = _ := by rw [← ENNReal.ofReal_add hμPos hνPos, mul_add]
  refine ⟨abs_euclidean_scaled_flat_norm_toReal_sub_le scale T U
    (flat_measure_difference_ne_top hs μ ν hscale)
    (flat_measure_difference_ne_top hs (μ.map q) (ν.map q) hscale), ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hD).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hscale hε)
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))

/-- A finite Borel representative partition of the compact carrier satisfies
(35.3) for the actual pushed-forward measures.

Math Workspace anchor: h-bd740140fe441f12
-/
theorem exists_compact_transport_flat_quantization (hs : IsCompact s)
    (μ ν : Measure s) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {scale ε : ℝ} (hscale : 0 < scale) (hε : 0 < ε) :
    ∃ q : s → s, Measurable q ∧ (range q).Finite ∧ (∀ x, q (q x) = q x) ∧
      (∀ y, MeasurableSet (q ⁻¹' {y}) ∧ Metric.diam (q ⁻¹' {y}) ≤ ε) ∧
      let T := compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν
      let U := compactTransportMeasureCurrent (μ.map q) - compactTransportMeasureCurrent (ν.map q)
      |(euclideanScaledFlatNorm scale T).toReal - (euclideanScaledFlatNorm scale U).toReal| ≤
          (euclideanScaledFlatNorm scale (T - U)).toReal ∧
        (euclideanScaledFlatNorm scale (T - U)).toReal ≤ scale * ε * (μ.real univ + ν.real univ) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  obtain ⟨q, hq, hRange, hIdem, hMove, hCells⟩ := exists_compact_transport_finite_quantization (K := s) hε
  refine ⟨q, hq, hRange, hIdem, hCells, ?_⟩
  exact compact_transport_flat_quantization_bound hs μ ν hq hscale.le hε.le
    fun x => (hMove x).trans (by linarith only [hε])

end MathLibrary.GeometricMeasureTheory
