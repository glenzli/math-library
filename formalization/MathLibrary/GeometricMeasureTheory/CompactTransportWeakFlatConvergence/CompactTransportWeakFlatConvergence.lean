import MathLibrary.GeometricMeasureTheory.CompactTransportWeakFlatConvergence.CompactTransportAtomicResidual
import MathLibrary.GeometricMeasureTheory.CompactTransportWeakFlatConvergence.CompactTransportContinuousWeights
import MathLibrary.GeometricMeasureTheory.CompactTransportFlatQuantization.CompactTransportFlatNormAlgebra
import MathLibrary.GeometricMeasureTheory.CompactTransportWeakFlatConvergence.CompactTransportSignedMoments
import MathLibrary.GeometricMeasureTheory.CompactTransportWeakFlatConvergence.CompactTransportWeightedQuantization

/-! # Weak convergence of signed measures in the actual scaled flat norm -/

open BoundedContinuousFunction Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- A finite signed measure on the compact carrier acts on ambient scalar
tests by integration against its actual Jordan difference. -/
def compactTransportSignedMeasureCurrent (σ : SignedMeasure s) : EuclideanZeroCurrent E :=
  compactTransportMeasureCurrent σ.toJordanDecomposition.posPart -
    compactTransportMeasureCurrent σ.toJordanDecomposition.negPart

theorem compact_transport_signed_measure_current_apply (σ : SignedMeasure s) (φ : EuclideanZeroTest E) :
    compactTransportSignedMeasureCurrent σ φ = bvSignedTestIntegral σ (fun x : s => φ (x : E)) :=
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
private theorem measure_real_univ_add (μ ν : Measure s) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ + ν).real univ = μ.real univ + ν.real univ := by
  rw [Measure.real, Measure.add_apply, ENNReal.toReal_add (measure_ne_top μ univ) (measure_ne_top ν univ)]
  rfl

/-- The flat norm of the difference of two compactly carried signed
measures is finite. -/
theorem compact_transport_signed_measure_difference_flat_ne_top (hs : IsCompact s)
    (σ τ : SignedMeasure s) {scale : ℝ} (hscale : 0 ≤ scale) :
    euclideanScaledFlatNorm scale
      (compactTransportSignedMeasureCurrent σ - compactTransportSignedMeasureCurrent τ) ≠ ⊤ := by
  let P := compactTransportSignedPositiveSum σ τ
  let N := compactTransportSignedNegativeSum σ τ
  have hSplit : compactTransportSignedMeasureCurrent σ - compactTransportSignedMeasureCurrent τ =
      compactTransportMeasureCurrent P - compactTransportMeasureCurrent N := by
    simp only [P, N, compactTransportSignedMeasureCurrent, compactTransportSignedPositiveSum,
      compactTransportSignedNegativeSum, compact_transport_measure_current_add]
    abel
  rw [hSplit]
  have h := euclidean_scaled_flat_norm_le_partial_transport_coupling_cost hs P N 0
    (zero_is_partial_transport_coupling P N) hscale
  exact (h.trans_lt ENNReal.ofReal_lt_top).ne

variable [LocallyCompactSpace E]

/-- Weak convergence of actual compactly carried signed measures with a
uniform total variation bound implies convergence in the scaled flat norm. -/
theorem tendsto_compact_transport_scaled_flat_norm_of_weak (hs : IsCompact s)
    (seq : ℕ → SignedMeasure s) (target : SignedMeasure s) {M scale : ℝ} (hscale : 0 < scale)
    (hMass : ∀ j, (seq j).totalVariation.real univ ≤ M)
    (hWeak : ∀ f : C(E, ℝ), Tendsto (fun j => bvSignedTestIntegral (seq j) (fun x : s => f (x : E)))
      atTop (𝓝 (bvSignedTestIntegral target (fun x : s => f (x : E))))) :
    Tendsto (fun j => (euclideanScaledFlatNorm scale
      (compactTransportSignedMeasureCurrent (seq j) - compactTransportSignedMeasureCurrent target)).toReal)
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => hb.trans_le ENNReal.toReal_nonneg
  · intro η hη
    let B := M + target.totalVariation.real univ
    have hM : 0 ≤ M := ENNReal.toReal_nonneg.trans (hMass 0)
    have hB : 0 ≤ B := add_nonneg hM ENNReal.toReal_nonneg
    let ε := (η / 2) / (scale * (B + 1))
    have hDen : 0 < scale * (B + 1) := mul_pos hscale (by linarith only [hB])
    have hε : 0 < ε := div_pos (by linarith only [hη]) hDen
    have hBudget : scale * ε * B ≤ η / 2 := by
      calc
        _ ≤ scale * ε * (B + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (mul_nonneg hscale.le hε.le)
        _ = _ := by dsimp [ε]; field_simp
    obtain ⟨n, p, w, hNonneg, hPartition, hNear⟩ :=
      exists_compact_transport_continuous_weights hs hε
    let wOn (i : Fin n) : C(s, ℝ) := (w i).comp ⟨Subtype.val, continuous_subtype_val⟩
    let P (j : ℕ) := (seq j).toJordanDecomposition.posPart + target.toJordanDecomposition.negPart
    let N (j : ℕ) := (seq j).toJordanDecomposition.negPart + target.toJordanDecomposition.posPart
    let a (j : ℕ) (i : Fin n) := Real.toNNReal (∫ x, wOn i x ∂P j)
    let b (j : ℕ) (i : Fin n) := Real.toNNReal (∫ x, wOn i x ∂N j)
    let error (j : ℕ) := ∑ i, |(a j i : ℝ) - b j i|
    have hConverges : Tendsto error atTop (𝓝 0) := by
      simpa only [error, a, b, wOn, P, N, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        compactTransportSignedPositiveSum, compactTransportSignedNegativeSum] using
        tendsto_compact_transport_signed_weight_errors hs seq target hWeak w (fun i x => hNonneg i x)
    have hSmall : ∀ᶠ j in atTop, error j < η / 2 :=
      (tendsto_order.mp hConverges).2 _ (by linarith only [hη])
    filter_upwards [hSmall] with j hj
    let P' := compactTransportWeightedAtomicMeasure (P j) p wOn
    let N' := compactTransportWeightedAtomicMeasure (N j) p wOn
    let F : EuclideanZeroCurrent E → ℝ≥0∞ := euclideanScaledFlatNorm scale
    let A := compactTransportMeasureCurrent (P j) - compactTransportMeasureCurrent P'
    let D := compactTransportMeasureCurrent P' - compactTransportMeasureCurrent N'
    let Z := compactTransportMeasureCurrent (N j) - compactTransportMeasureCurrent N'
    have hA := euclidean_scaled_flat_norm_le_weighted_quantization hs (P j) p wOn
      (fun i x => hNonneg i x) hPartition hscale.le hNear
    have hZ := euclidean_scaled_flat_norm_le_weighted_quantization hs (N j) p wOn
      (fun i x => hNonneg i x) hPartition hscale.le hNear
    have hD : F D ≤ ENNReal.ofReal (error j) :=
      euclidean_scaled_flat_norm_le_atomic_residual hs p (a j) (b j) hscale.le
    have hSplit : compactTransportSignedMeasureCurrent (seq j) - compactTransportSignedMeasureCurrent target =
        (A + D) + -Z := by
      dsimp only [A, D, Z, P, N, compactTransportSignedMeasureCurrent]
      simp only [compact_transport_measure_current_add]
      abel
    have hTerms : F ((A + D) + -Z) ≤ F A + F D + F Z := by
      calc
        _ ≤ F (A + D) + F (-Z) := euclidean_scaled_flat_norm_add_le scale (A + D) (-Z)
        _ = F (A + D) + F Z := by rw [show F (-Z) = F Z from euclidean_scaled_flat_norm_neg scale Z]
        _ ≤ _ := add_le_add (euclidean_scaled_flat_norm_add_le scale A D) le_rfl
    have hNonnegError : 0 ≤ error j := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hPositive (μ : Measure s) : 0 ≤ scale * ε * μ.real univ :=
      mul_nonneg (mul_nonneg hscale.le hε.le) ENNReal.toReal_nonneg
    have hTotal : (P j).real univ + (N j).real univ ≤ B := by
      calc
        _ = (seq j).totalVariation.real univ + target.totalVariation.real univ := by
          simp only [P, N, SignedMeasure.totalVariation, measure_real_univ_add]
          ring
        _ ≤ _ := add_le_add (hMass j) le_rfl
    have hValue : F ((A + D) + -Z) ≤ ENNReal.ofReal (scale * ε * B + error j) := by
      calc
        _ ≤ ENNReal.ofReal (scale * ε * (P j).real univ) + ENNReal.ofReal (error j) +
            ENNReal.ofReal (scale * ε * (N j).real univ) :=
          hTerms.trans (add_le_add (add_le_add hA hD) hZ)
        _ = ENNReal.ofReal (scale * ε * ((P j).real univ + (N j).real univ) + error j) := by
          rw [← ENNReal.ofReal_add (hPositive (P j)) hNonnegError,
            ← ENNReal.ofReal_add (add_nonneg (hPositive (P j)) hNonnegError) (hPositive (N j))]
          congr 1
          ring
        _ ≤ _ := ENNReal.ofReal_le_ofReal
          (add_le_add (mul_le_mul_of_nonneg_left hTotal (mul_nonneg hscale.le hε.le)) le_rfl)
    have hReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hValue).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (mul_nonneg hscale.le hε.le) hB) hNonnegError))
    change (F _).toReal < η
    rw [hSplit]
    exact hReal.trans_lt (by linarith only [hBudget, hj])

/-- The original extended nonnegative flat norms themselves tend to zero.

Math Workspace anchor: h-7d9e14d5a6eb211c
-/
theorem tendsto_compact_transport_scaled_flat_norm (hs : IsCompact s)
    (seq : ℕ → SignedMeasure s) (target : SignedMeasure s) {M scale : ℝ} (hscale : 0 < scale)
    (hMass : ∀ j, (seq j).totalVariation.real univ ≤ M)
    (hWeak : ∀ f : C(E, ℝ), Tendsto (fun j => bvSignedTestIntegral (seq j) (fun x : s => f (x : E)))
      atTop (𝓝 (bvSignedTestIntegral target (fun x : s => f (x : E))))) :
    Tendsto (fun j => euclideanScaledFlatNorm scale
      (compactTransportSignedMeasureCurrent (seq j) - compactTransportSignedMeasureCurrent target))
      atTop (𝓝 0) := by
  let distance (j : ℕ) := euclideanScaledFlatNorm scale
    (compactTransportSignedMeasureCurrent (seq j) - compactTransportSignedMeasureCurrent target)
  have hReal : Tendsto (fun j => (distance j).toReal) atTop (𝓝 0) :=
    tendsto_compact_transport_scaled_flat_norm_of_weak hs seq target hscale hMass hWeak
  have hActual : ENNReal.ofReal ∘ (fun j => (distance j).toReal) = distance := by
    funext j
    exact ENNReal.ofReal_toReal (compact_transport_signed_measure_difference_flat_ne_top hs (seq j) target hscale.le)
  simpa only [hActual, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hReal

end MathLibrary.GeometricMeasureTheory
