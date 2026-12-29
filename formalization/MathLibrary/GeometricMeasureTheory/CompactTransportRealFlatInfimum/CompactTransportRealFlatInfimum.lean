import MathLibrary.GeometricMeasureTheory.CompactTransportSignedScaleLimits.CompactTransportSmoothFlatLower

/-! # The finite real infimum defining the scaled flat norm -/

open scoped ENNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a compactly supported real normal zero-current the ambient flat norm
is finite and its real value takes the infimum over all compact normal fillings.

Math Workspace anchor: h-834a5798afafa040
-/
theorem euclidean_scaled_flat_norm_real_infimum {T : EuclideanZeroCurrent E}
    (hT : IsCompactFiniteEuclideanCurrent T) {scale : ℝ} (hScale : 0 < scale) :
    euclideanScaledFlatNorm scale T < ⊤ ∧
      (euclideanScaledFlatNorm scale T).toReal =
        ⨅ d : EuclideanFlatDecomposition T,
          (euclideanCurrentMass d.residual).toReal + scale * (euclideanCurrentMass d.filling).toReal := by
  refine ⟨(euclidean_scaled_flat_norm_le_mass hT scale).trans_lt (lt_top_iff_ne_top.mpr hT.2), ?_⟩
  unfold euclideanScaledFlatNorm
  have hFinite (d : EuclideanFlatDecomposition T) :
      euclideanCurrentMass d.residual + ENNReal.ofReal scale * euclideanCurrentMass d.filling ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨d.residual_finite.2, ENNReal.mul_ne_top ENNReal.ofReal_ne_top d.filling_normal.1.2⟩
  rw [ENNReal.toReal_iInf hFinite]
  congr 1
  funext d
  rw [ENNReal.toReal_add d.residual_finite.2
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top d.filling_normal.1.2),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hScale.le]

end MathLibrary.GeometricMeasureTheory
