import MathLibrary.GeometricMeasureTheory.HausdorffNormalization.NormalizedHausdorffMeasure
import MathLibrary.Analysis.Area.LinearHausdorffArea

open MathLibrary.Analysis MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The normalization by the unit cube is exactly Mathlib's Euclidean
Hausdorff measure in every ambient space. Its scalar is determined by the
value on the Euclidean unit cube.

Math Workspace anchor: h-e834c5ea3c5e6b04
-/
theorem normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (m : ℕ) :
    (normalizedHausdorffMeasure m : Measure X) = μHE[m] := by
  let c := hausdorffCubeConstant m
  let k := addHaarScalarFactor (volume : Measure 𝔼[m]) (μH[(m : ℝ)] : Measure 𝔼[m])
  have hc := hausdorffCubeConstant_pos_lt_top m
  have hMeasures : (normalizedHausdorffMeasure m : Measure 𝔼[m]) = μHE[m] := by
    rw [normalizedHausdorffMeasure_eq_volume, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  have hEval := congrArg (fun μ : Measure 𝔼[m] => μ (euclideanUnitCube m)) hMeasures
  have hMul : c⁻¹ * c = (k : ℝ≥0∞) * c := by
    simpa only [normalizedHausdorffMeasure, euclideanHausdorffMeasure_def, Measure.smul_apply,
      smul_eq_mul, Measure.nnreal_smul_coe_apply] using hEval
  have hScalars : c⁻¹ = (k : ℝ≥0∞) := by
    have h := congrArg (fun z : ℝ≥0∞ => z * c⁻¹) hMul
    change c⁻¹ * c * c⁻¹ = (k : ℝ≥0∞) * c * c⁻¹ at h
    have hZero : c ≠ 0 := hc.1.ne'
    have hFinite : c ≠ ∞ := hc.2.ne
    simpa only [ENNReal.mul_inv_cancel_right hZero hFinite] using h
  apply Measure.ext
  intro S _
  simp only [normalizedHausdorffMeasure, euclideanHausdorffMeasure_def, Measure.smul_apply,
    smul_eq_mul, Measure.nnreal_smul_coe_apply]
  change c⁻¹ * μH[(m : ℝ)] S = (k : ℝ≥0∞) * μH[(m : ℝ)] S
  rw [hScalars]

/-- The actual range of a full-column-rank map has an orthogonal chart whose
transported Lebesgue measure is the normalized Hausdorff measure on the range.

Math Workspace anchor: h-e834c5ea3c5e6b04
-/
theorem normalizedHausdorffMeasure_linear_range_orthogonal_volume {m n : ℕ}
    (A : 𝔼[m] →L[ℝ] 𝔼[n]) (hA : Function.Injective A) :
    ∃ Q : 𝔼[m] ≃ₗᵢ[ℝ] A.toLinearMap.range,
      Measure.map (fun x => (Q x : 𝔼[n])) volume =
        (normalizedHausdorffMeasure m).restrict (A.toLinearMap.range : Set 𝔼[n]) := by
  let P := A.toLinearMap.range
  have hDim : Module.finrank ℝ P = m :=
    (LinearMap.finrank_range_of_inj hA).trans finrank_euclideanSpace_fin
  let Q : 𝔼[m] ≃ₗᵢ[ℝ] P := ((stdOrthonormalBasis ℝ P).reindex (finCongr hDim)).repr.symm
  exact ⟨Q, normalizedHausdorffMeasure_affinePlane_map P.toAffineSubspace Q.toIsometryEquiv⟩

/-- For full column rank, the actual Euclidean linear image has normalized
area equal to its source Lebesgue measure times the positive Gram Jacobian.

Math Workspace anchor: h-e834c5ea3c5e6b04
-/
theorem normalizedHausdorffMeasure_image_linear_full_rank {m n : ℕ}
    (A : 𝔼[m] →L[ℝ] 𝔼[n]) (hA : Function.Injective A) (S : Set 𝔼[m]) :
    0 < rectangular_gram_jacobian A ∧
      normalizedHausdorffMeasure m (A '' S) = ENNReal.ofReal (rectangular_gram_jacobian A) * volume S := by
  refine ⟨(rectangular_gram_jacobian_pos_iff A).mpr hA, ?_⟩
  rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure]
  exact euclidean_hausdorff_measure_image_linear_map A S

/-- The actual image of every source set has zero source-dimensional normalized
Hausdorff measure when its rank is smaller than the source dimension.

Math Workspace anchor: h-e834c5ea3c5e6b04
-/
theorem normalizedHausdorffMeasure_image_linear_rank_deficient {m n : ℕ}
    (A : 𝔼[m] →L[ℝ] 𝔼[n]) (hRank : Module.finrank ℝ A.toLinearMap.range < m) (S : Set 𝔼[m]) :
    normalizedHausdorffMeasure m (A '' S) = 0 := by
  have hA : ¬ Function.Injective A := fun h =>
    hRank.ne ((LinearMap.finrank_range_of_inj h).trans finrank_euclideanSpace_fin)
  rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure, euclidean_hausdorff_measure_image_linear_map,
    rectangular_gram_jacobian_eq_zero_of_not_injective A hA, ENNReal.ofReal_zero, zero_mul]

end MathLibrary.GeometricMeasureTheory
