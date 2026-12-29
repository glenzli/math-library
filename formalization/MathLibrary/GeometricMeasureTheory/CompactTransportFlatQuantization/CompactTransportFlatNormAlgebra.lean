import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportCurrentCore

/-! # Algebra of the decomposition-defined scaled flat norm -/

open Set
open scoped Distributions ENNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The mass bound follows directly by testing the sum of two currents. -/
theorem euclidean_current_mass_add_le (T U : EuclideanCurrent E F) :
    euclideanCurrentMass (T + U) ≤ euclideanCurrentMass T + euclideanCurrentMass U := by
  apply euclidean_current_mass_le
  intro φ hφ
  rw [ContinuousLinearMap.add_apply]
  calc
    _ ≤ ENNReal.ofReal (|T φ| + |U φ|) := ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ENNReal.ofReal |T φ| + ENNReal.ofReal |U φ| :=
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add (euclidean_current_test_le_mass T φ hφ)
      (euclidean_current_test_le_mass U φ hφ)

theorem euclidean_current_mass_neg (T : EuclideanCurrent E F) :
    euclideanCurrentMass (-T) = euclideanCurrentMass T := by
  simp only [euclideanCurrentMass, ContinuousLinearMap.neg_apply, abs_neg]

private theorem euclidean_current_mass_add_ne_top {T U : EuclideanCurrent E F}
    (hT : euclideanCurrentMass T ≠ ⊤) (hU : euclideanCurrentMass U ≠ ⊤) :
    euclideanCurrentMass (T + U) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hT, hU⟩) (euclidean_current_mass_add_le T U)

theorem IsCompactFiniteEuclideanCurrent.add {T U : EuclideanCurrent E F}
    (hT : IsCompactFiniteEuclideanCurrent T) (hU : IsCompactFiniteEuclideanCurrent U) :
    IsCompactFiniteEuclideanCurrent (T + U) := by
  obtain ⟨⟨K, hK, hTK⟩, hTM⟩ := hT
  obtain ⟨⟨L, hL, hUL⟩, hUM⟩ := hU
  refine ⟨⟨K ∪ L, hK.union hL, ?_⟩, euclidean_current_mass_add_ne_top hTM hUM⟩
  intro φ hφ
  rw [ContinuousLinearMap.add_apply, hTK φ (hφ.mono_right subset_union_left),
    hUL φ (hφ.mono_right subset_union_right), add_zero]

theorem IsCompactFiniteEuclideanCurrent.neg {T : EuclideanCurrent E F}
    (hT : IsCompactFiniteEuclideanCurrent T) : IsCompactFiniteEuclideanCurrent (-T) := by
  obtain ⟨⟨K, hK, hTK⟩, hTM⟩ := hT
  refine ⟨⟨K, hK, ?_⟩, (euclidean_current_mass_neg T).trans_ne hTM⟩
  intro φ hφ
  rw [ContinuousLinearMap.neg_apply, hTK φ hφ, neg_zero]

theorem euclidean_current_boundary_add (T U : EuclideanOneCurrent E) :
    euclideanCurrentBoundary (T + U) = euclideanCurrentBoundary T + euclideanCurrentBoundary U := by
  ext φ
  simp only [euclideanCurrentBoundary_apply, ContinuousLinearMap.add_apply]

theorem euclidean_current_boundary_neg (T : EuclideanOneCurrent E) :
    euclideanCurrentBoundary (-T) = -euclideanCurrentBoundary T := by
  ext φ
  simp only [euclideanCurrentBoundary_apply, ContinuousLinearMap.neg_apply]

theorem IsCompactNormalEuclideanOneCurrent.add {T U : EuclideanOneCurrent E}
    (hT : IsCompactNormalEuclideanOneCurrent T) (hU : IsCompactNormalEuclideanOneCurrent U) :
    IsCompactNormalEuclideanOneCurrent (T + U) := by
  refine ⟨hT.1.add hU.1, ?_⟩
  rw [euclidean_current_boundary_add]
  exact euclidean_current_mass_add_ne_top hT.2 hU.2

theorem IsCompactNormalEuclideanOneCurrent.neg {T : EuclideanOneCurrent E}
    (hT : IsCompactNormalEuclideanOneCurrent T) : IsCompactNormalEuclideanOneCurrent (-T) := by
  refine ⟨hT.1.neg, ?_⟩
  rw [euclidean_current_boundary_neg, euclidean_current_mass_neg]
  exact hT.2

/-- The componentwise sum remains admissible, with compact supports in the corresponding unions. -/
def EuclideanFlatDecomposition.add {T U : EuclideanZeroCurrent E}
    (d : EuclideanFlatDecomposition T) (e : EuclideanFlatDecomposition U) :
    EuclideanFlatDecomposition (T + U) where
  residual := d.residual + e.residual
  filling := d.filling + e.filling
  residual_finite := d.residual_finite.add e.residual_finite
  filling_normal := d.filling_normal.add e.filling_normal
  eq_decomposition := by
    calc
      _ = (d.residual + euclideanCurrentBoundary d.filling) +
          (e.residual + euclideanCurrentBoundary e.filling) :=
        congrArg₂ (· + ·) d.eq_decomposition e.eq_decomposition
      _ = _ := by rw [euclidean_current_boundary_add]; abel

/-- Negating both components preserves admissibility. -/
def EuclideanFlatDecomposition.neg {T : EuclideanZeroCurrent E}
    (d : EuclideanFlatDecomposition T) : EuclideanFlatDecomposition (-T) where
  residual := -d.residual
  filling := -d.filling
  residual_finite := d.residual_finite.neg
  filling_normal := d.filling_normal.neg
  eq_decomposition := by
    calc
      _ = -(d.residual + euclideanCurrentBoundary d.filling) := congrArg Neg.neg d.eq_decomposition
      _ = _ := by rw [euclidean_current_boundary_neg, neg_add_rev, add_comm]

/-- The triangle inequality holds in extended nonnegative reals for all zero-currents. -/
theorem euclidean_scaled_flat_norm_add_le (scale : ℝ) (T U : EuclideanZeroCurrent E) :
    euclideanScaledFlatNorm scale (T + U) ≤
      euclideanScaledFlatNorm scale T + euclideanScaledFlatNorm scale U := by
  unfold euclideanScaledFlatNorm
  refine ENNReal.le_iInf_add_iInf fun d e => ?_
  calc
    _ ≤ euclideanCurrentMass (d.residual + e.residual) +
        ENNReal.ofReal scale * euclideanCurrentMass (d.filling + e.filling) :=
      euclidean_scaled_flat_norm_le_of_decomposition (d.add e)
    _ ≤ (euclideanCurrentMass d.residual + euclideanCurrentMass e.residual) +
        ENNReal.ofReal scale * (euclideanCurrentMass d.filling + euclideanCurrentMass e.filling) :=
      add_le_add (euclidean_current_mass_add_le d.residual e.residual)
        (mul_le_mul_right (euclidean_current_mass_add_le d.filling e.filling) _)
    _ = _ := by rw [mul_add]; ac_rfl

private theorem euclidean_scaled_flat_norm_neg_le (scale : ℝ) (T : EuclideanZeroCurrent E) :
    euclideanScaledFlatNorm scale (-T) ≤ euclideanScaledFlatNorm scale T := by
  unfold euclideanScaledFlatNorm
  refine le_iInf fun d => ?_
  simpa only [EuclideanFlatDecomposition.neg, euclidean_current_mass_neg] using
    (euclidean_scaled_flat_norm_le_of_decomposition (scale := scale) d.neg)

/-- The scaled flat norm is unchanged under reversal of sign. -/
theorem euclidean_scaled_flat_norm_neg (scale : ℝ) (T : EuclideanZeroCurrent E) :
    euclideanScaledFlatNorm scale (-T) = euclideanScaledFlatNorm scale T :=
  le_antisymm (euclidean_scaled_flat_norm_neg_le scale T)
    (by simpa only [neg_neg] using euclidean_scaled_flat_norm_neg_le scale (-T))

/-- For finite flat values, the difference of real flat values is bounded by the flat
value of the difference current. -/
theorem abs_euclidean_scaled_flat_norm_toReal_sub_le (scale : ℝ) (T U : EuclideanZeroCurrent E)
    (hT : euclideanScaledFlatNorm scale T ≠ ⊤) (hU : euclideanScaledFlatNorm scale U ≠ ⊤) :
    |(euclideanScaledFlatNorm scale T).toReal - (euclideanScaledFlatNorm scale U).toReal| ≤
      (euclideanScaledFlatNorm scale (T - U)).toReal := by
  have hSubBound : euclideanScaledFlatNorm scale (T - U) ≤
      euclideanScaledFlatNorm scale T + euclideanScaledFlatNorm scale U := by
    simpa only [sub_eq_add_neg, euclidean_scaled_flat_norm_neg] using
      euclidean_scaled_flat_norm_add_le scale T (-U)
  have hSub : euclideanScaledFlatNorm scale (T - U) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hT, hU⟩) hSubBound
  have hTBound : euclideanScaledFlatNorm scale T ≤
      euclideanScaledFlatNorm scale (T - U) + euclideanScaledFlatNorm scale U := by
    simpa only [sub_add_cancel] using euclidean_scaled_flat_norm_add_le scale (T - U) U
  have hReverse : euclideanScaledFlatNorm scale (U - T) =
      euclideanScaledFlatNorm scale (T - U) := by
    simpa only [neg_sub] using euclidean_scaled_flat_norm_neg scale (T - U)
  have hUBound : euclideanScaledFlatNorm scale U ≤
      euclideanScaledFlatNorm scale (T - U) + euclideanScaledFlatNorm scale T := by
    simpa only [sub_add_cancel, hReverse] using
      euclidean_scaled_flat_norm_add_le scale (U - T) T
  have hTReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hSub, hU⟩) hTBound
  have hUReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hSub, hT⟩) hUBound
  rw [ENNReal.toReal_add hSub hU] at hTReal
  rw [ENNReal.toReal_add hSub hT] at hUReal
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end MathLibrary.GeometricMeasureTheory
