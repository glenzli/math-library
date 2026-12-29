import MathLibrary.GeometricMeasureTheory.CompactTransportCompactDuality.CompactTransportMeasureFlatDuality
import MathLibrary.GeometricMeasureTheory.CompactTransportWeakFlatConvergence.CompactTransportWeakFlatConvergence
import MathLibrary.GeometricMeasureTheory.CompactTransportWeakFlatConvergence.CompactTransportWeakUniformTests

/-! # Weak flat convergence via the maximizing tests in the textbook solution -/

open BoundedContinuousFunction Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- Restrict the actual ambient maximizing test for the two positive sums
of the Jordan components. Its pairing with the original signed difference
equals the ambient scaled flat norm. -/
theorem exists_compact_transport_signed_flat_maximizing_test (hs : IsCompact s)
    (S T : SignedMeasure s) {L : ℝ≥0} (hL : 0 < L) :
    ∃ f ∈ partialTransportTests s L,
      let F := euclideanScaledFlatNorm L
        (compactTransportSignedMeasureCurrent S - compactTransportSignedMeasureCurrent T)
      let value := bvSignedTestIntegral S f - bvSignedTestIntegral T f
      F = ENNReal.ofReal value ∧ F.toReal = value := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let P : FiniteMeasure s := ⟨compactTransportSignedPositiveSum S T, inferInstance⟩
  let N : FiniteMeasure s := ⟨compactTransportSignedNegativeSum S T, inferInstance⟩
  obtain ⟨_, g, _, _, hg, hBound, _, _, hFlat, hReal, hRead, _, _, _⟩ :=
    compact_measure_flat_partial_transport_duality hs P N hL
  let f : s →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x : s => g (x : E), hg.continuous.comp continuous_subtype_val⟩
  have hf : f ∈ partialTransportTests s L := by
    change (∀ x : s, |g (x : E)| ≤ 1) ∧ LipschitzWith L (fun x : s => g (x : E))
    exact ⟨fun x => hBound x, hg.restrict s⟩
  have hCurrent :
      compactTransportSignedMeasureCurrent S - compactTransportSignedMeasureCurrent T =
        compactTransportMeasureCurrent P.toMeasure - compactTransportMeasureCurrent N.toMeasure := by
    change _ = compactTransportMeasureCurrent (compactTransportSignedPositiveSum S T) -
      compactTransportMeasureCurrent (compactTransportSignedNegativeSum S T)
    simp only [compactTransportSignedMeasureCurrent, compactTransportSignedPositiveSum,
      compactTransportSignedNegativeSum, compact_transport_measure_current_add]
    abel
  have hPairing :
      ((∫ x : s, g x ∂P.toMeasure) - ∫ x : s, g x ∂N.toMeasure) =
        bvSignedTestIntegral S f - bvSignedTestIntegral T f := by
    change ((∫ x : s, f x ∂compactTransportSignedPositiveSum S T) -
      ∫ x : s, f x ∂compactTransportSignedNegativeSum S T) = _
    unfold compactTransportSignedPositiveSum compactTransportSignedNegativeSum bvSignedTestIntegral
    rw [integral_add_measure (f.integrable _) (f.integrable _),
      integral_add_measure (f.integrable _) (f.integrable _)]
    ring
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hCurrent, hFlat, hRead, hPairing]
  · rw [hCurrent, hReal, hRead, hPairing]

/-- Uniform convergence of the signed pairings on the compact family of
admissible tests applies in particular to the sequence of optimal tests.

Math Workspace anchor: h-1b5a452fb15d0060

Math Workspace anchor: h-1b5a452fb15d0060
-/
theorem tendsto_compact_transport_scaled_flat_norm_original_answer (hs : IsCompact s)
    (S : ℕ → SignedMeasure s) (T : SignedMeasure s) (L M : ℝ≥0) (hL : 0 < L)
    (hMass : ∀ n, (S n).totalVariation.real univ ≤ (M : ℝ))
    (hWeak : ∀ f : C(E, ℝ), Tendsto (fun n => bvSignedTestIntegral (S n) (fun x : s => f (x : E)))
      atTop (𝓝 (bvSignedTestIntegral T (fun x : s => f (x : E))))) :
    Tendsto (fun n => euclideanScaledFlatNorm L
      (compactTransportSignedMeasureCurrent (S n) - compactTransportSignedMeasureCurrent T))
      atTop (𝓝 0) := by
  have hUniform := tendstoUniformlyOn_compact_transport_signed_tests hs S T L M hMass hWeak
  choose f hf hValue _ using fun n => exists_compact_transport_signed_flat_maximizing_test
    hs (S n) T hL
  let reading (n : ℕ) := bvSignedTestIntegral (S n) (f n) - bvSignedTestIntegral T (f n)
  have hReading : Tendsto reading atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUniform ε hε] with n hn
    have hClose := hn (f n) (hf n)
    rw [dist_comm] at hClose
    simpa only [reading, Real.dist_eq, sub_zero] using hClose
  have hConvert : ENNReal.ofReal ∘ reading = fun n => euclideanScaledFlatNorm L
      (compactTransportSignedMeasureCurrent (S n) - compactTransportSignedMeasureCurrent T) :=
    funext fun n => (hValue n).symm
  simpa only [hConvert, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hReading

end MathLibrary.GeometricMeasureTheory
