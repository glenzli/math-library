import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.BVSignedTestIntegral

/-! # Signed weight errors for weakly convergent measures on a compact carrier -/

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

/-- The positive sum used to represent a difference of signed measures. -/
abbrev compactTransportSignedPositiveSum {X : Type*} [MeasurableSpace X]
    (S T : SignedMeasure X) : Measure X :=
  S.toJordanDecomposition.posPart + T.toJordanDecomposition.negPart

/-- The negative sum used to represent a difference of signed measures. -/
abbrev compactTransportSignedNegativeSum {X : Type*} [MeasurableSpace X]
    (S T : SignedMeasure X) : Measure X :=
  S.toJordanDecomposition.negPart + T.toJordanDecomposition.posPart

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] {s : Set E}
variable {ι : Type*} [Fintype ι]

/-- The discrepancy of any fixed finite family of nonnegative weights
tends to zero under weak convergence against actual ambient continuous
tests. The two positive sums are those of the genuine Jordan parts. -/
theorem tendsto_compact_transport_signed_weight_errors (hs : IsCompact s)
    (S : ℕ → SignedMeasure s) (T : SignedMeasure s)
    (hWeak : ∀ f : C(E, ℝ), Tendsto (fun n => bvSignedTestIntegral (S n) (fun x : s => f (x : E)))
      atTop (𝓝 (bvSignedTestIntegral T (fun x : s => f (x : E)))))
    (w : ι → C(E, ℝ)) (hNonneg : ∀ i (x : s), 0 ≤ w i (x : E)) :
    Tendsto (fun n => ∑ i, |((∫ x : s, w i (x : E) ∂compactTransportSignedPositiveSum (S n) T).toNNReal : ℝ) -
      ((∫ x : s, w i (x : E) ∂compactTransportSignedNegativeSum (S n) T).toNNReal : ℝ)|)
      atTop (𝓝 (0 : ℝ)) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hIntegrable (i : ι) (μ : Measure s) [IsFiniteMeasure μ] :
      Integrable (fun x : s => w i (x : E)) μ := by
    have hCont : Continuous (fun x : s => w i (x : E)) :=
      (w i).continuous.comp continuous_subtype_val
    exact hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDifference (i : ι) (n : ℕ) :
      ((∫ x : s, w i (x : E) ∂compactTransportSignedPositiveSum (S n) T).toNNReal : ℝ) -
        ((∫ x : s, w i (x : E) ∂compactTransportSignedNegativeSum (S n) T).toNNReal : ℝ) =
      bvSignedTestIntegral (S n) (fun x : s => w i (x : E)) -
        bvSignedTestIntegral T (fun x : s => w i (x : E)) := by
    rw [Real.coe_toNNReal _ (integral_nonneg (hNonneg i)),
      Real.coe_toNNReal _ (integral_nonneg (hNonneg i))]
    unfold compactTransportSignedPositiveSum compactTransportSignedNegativeSum
    rw [integral_add_measure (hIntegrable i _) (hIntegrable i _),
      integral_add_measure (hIntegrable i _) (hIntegrable i _)]
    unfold bvSignedTestIntegral
    ring
  have hAbsolute (i : ι) : Tendsto
      (fun n => |((∫ x : s, w i (x : E) ∂compactTransportSignedPositiveSum (S n) T).toNNReal : ℝ) -
        ((∫ x : s, w i (x : E) ∂compactTransportSignedNegativeSum (S n) T).toNNReal : ℝ)|)
      atTop (𝓝 (0 : ℝ)) := by
    let limit := bvSignedTestIntegral T (fun x : s => w i (x : E))
    have hConstant : Tendsto (fun _ : ℕ => limit) atTop (𝓝 limit) := tendsto_const_nhds
    simpa only [hDifference, limit, sub_self, abs_zero] using
      ((hWeak (w i)).sub hConstant).abs
  simpa only [Finset.sum_const_zero] using
    tendsto_finset_sum Finset.univ (fun i _ => hAbsolute i)

end MathLibrary.GeometricMeasureTheory
