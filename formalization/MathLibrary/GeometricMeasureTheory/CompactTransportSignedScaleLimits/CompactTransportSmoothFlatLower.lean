import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportCurrentCore

/-! # Bounds of the actual flat norm using smooth compactly supported tests -/

open Filter Set
open scoped BoundedContinuousFunction Distributions ENNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem euclidean_current_mass_zero : euclideanCurrentMass (0 : EuclideanCurrent E F) = 0 := by
  apply le_antisymm (euclidean_current_mass_le _ ?_) (zero_le _)
  intro φ _
  simp

/-- The zero filling is admissible for a compactly supported finite-mass zero-current. -/
theorem euclidean_scaled_flat_norm_le_mass {T : EuclideanZeroCurrent E}
    (hT : IsCompactFiniteEuclideanCurrent T) (scale : ℝ) :
    euclideanScaledFlatNorm scale T ≤ euclideanCurrentMass T := by
  have hZero : IsCompactNormalEuclideanOneCurrent (0 : EuclideanOneCurrent E) := by
    refine ⟨⟨⟨∅, isCompact_empty, fun _ _ => rfl⟩, by simp [euclidean_current_mass_zero]⟩, ?_⟩
    simp [euclideanCurrentBoundary, euclidean_current_mass_zero]
  let d : EuclideanFlatDecomposition T :=
    { residual := T
      filling := 0
      residual_finite := hT
      filling_normal := hZero
      eq_decomposition := by simp [euclideanCurrentBoundary] }
  simpa [d, euclidean_current_mass_zero] using
    (euclidean_scaled_flat_norm_le_of_decomposition (scale := scale) d)

/-- A smooth unit-bounded function with differential of norm at most the
scale reads at most the genuine flat norm over all admissible fillings. -/
theorem ofReal_abs_euclidean_current_apply_le_scaled_flat_norm {scale : ℝ}
    (hscale : 0 < scale) (T : EuclideanZeroCurrent E) (φ : EuclideanZeroTest E)
    (hφ : ∀ x, |φ x| ≤ 1) (hD : ∀ x, ‖fderiv ℝ (φ : E → ℝ) x‖ ≤ scale) :
    ENNReal.ofReal |T φ| ≤ euclideanScaledFlatNorm scale T := by
  let ψ : EuclideanOneTest E := scale⁻¹ • TestFunction.fderivCLM ℝ ⊤ ⊤ φ
  have hψ (x : E) : ‖ψ x‖ ≤ 1 := by
    change ‖scale⁻¹ • (TestFunction.fderivCLM ℝ ⊤ ⊤ φ : EuclideanOneTest E) x‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hscale.le), euclideanTest_fderiv_apply]
    exact (mul_le_mul_of_nonneg_left (hD x) (inv_nonneg.mpr hscale.le)).trans_eq
      (inv_mul_cancel₀ hscale.ne')
  refine le_iInf fun d => ?_
  have hBoundary : euclideanCurrentBoundary d.filling φ = scale * d.filling ψ := by
    change d.filling (TestFunction.fderivCLM ℝ ⊤ ⊤ φ) = scale * d.filling ψ
    rw [show ψ = scale⁻¹ • TestFunction.fderivCLM ℝ ⊤ ⊤ φ from rfl,
      map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hscale.ne', one_mul]
  have hAction : T φ = d.residual φ + scale * d.filling ψ :=
    (congrArg (fun C : EuclideanZeroCurrent E => C φ) d.eq_decomposition).trans
      (by rw [ContinuousLinearMap.add_apply, hBoundary])
  calc
    _ ≤ ENNReal.ofReal (|d.residual φ| + scale * |d.filling ψ|) := by
      apply ENNReal.ofReal_le_ofReal
      rw [hAction]
      simpa only [abs_mul, abs_of_pos hscale] using abs_add_le (d.residual φ) (scale * d.filling ψ)
    _ = ENNReal.ofReal |d.residual φ| + ENNReal.ofReal scale * ENNReal.ofReal |d.filling ψ| := by
      rw [ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg hscale.le (abs_nonneg _)), ENNReal.ofReal_mul hscale.le]
    _ ≤ _ := add_le_add (euclidean_current_test_le_mass _ φ (fun x => by simpa using hφ x))
      (mul_le_mul_right (euclidean_current_test_le_mass _ ψ hψ) _)

/-- As the cost of filling grows, the flat norm tends to the actual mass. -/
theorem tendsto_euclidean_scaled_flat_norm_atTop (T : EuclideanZeroCurrent E)
    (hT : IsCompactFiniteEuclideanCurrent T) :
    Tendsto (fun scale : ℝ => euclideanScaledFlatNorm scale T) atTop (𝓝 (euclideanCurrentMass T)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨φ, hφ⟩ := lt_iSup_iff.mp ha
    let dφ : E →ᵇ (E →L[ℝ] ℝ) := TestFunction.toBoundedContinuousFunctionCLM ℝ
      (TestFunction.fderivCLM ℝ ⊤ ⊤ φ.val)
    filter_upwards [eventually_ge_atTop (max 1 ‖dφ‖)] with scale hscale
    have hPositive : 0 < scale := zero_lt_one.trans_le ((le_max_left _ _).trans hscale)
    have hD : ∀ x, ‖fderiv ℝ (φ.val : E → ℝ) x‖ ≤ scale := by
      intro x
      rw [← euclideanTest_fderiv_apply]
      exact (dφ.norm_coe_le_norm x).trans ((le_max_right _ _).trans hscale)
    exact hφ.trans_le (ofReal_abs_euclidean_current_apply_le_scaled_flat_norm hPositive T φ.val
      (fun x => by simpa using φ.property x) hD)
  · intro b hb
    exact Eventually.of_forall fun scale => (euclidean_scaled_flat_norm_le_mass hT scale).trans_lt hb

end MathLibrary.GeometricMeasureTheory
