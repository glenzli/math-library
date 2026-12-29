import MathLibrary.GeometricMeasureTheory.CompactRieszEnergy.CompactRieszEnergy
import MathLibrary.GeometricMeasureTheory.RieszProjection.RieszProjectionAverage

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

private abbrev ProjectionPlane := EuclideanSpace ℝ (Fin 2)

/-- Orthogonal scalar projection onto the true unit direction contracts
the Euclidean distance.

Math Workspace anchor: h-9031c58b448666db
-/
theorem planeScalarProjection_lipschitzWith (θ : ℝ) : LipschitzWith 1 (planeScalarProjection θ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, ← planeScalarProjection_sub, planeScalarProjection, NNReal.coe_one, one_mul,
    dist_eq_norm]
  calc
    _ ≤ ‖x-y‖ * ‖planeUnitDirection θ‖ := abs_real_inner_le_norm _ _
    _ = _ := by rw [norm_planeUnitDirection, mul_one]

/-- In every direction, the projected dimension is bounded by both the
original dimension and the dimension of the target line.

Math Workspace anchor: h-9031c58b448666db
-/
theorem dimH_planeScalarProjection_le (θ : ℝ) (E : Set (EuclideanSpace ℝ (Fin 2))) :
    dimH (planeScalarProjection θ '' E) ≤ min 1 (dimH E) := by
  exact le_min ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)
    ((planeScalarProjection_lipschitzWith θ).dimH_image_le E)

/-- Every direction has dimension zero when the source has dimension zero.

Math Workspace anchor: h-9031c58b448666db
-/
theorem dimH_planeScalarProjection_eq_zero (θ : ℝ) {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : dimH E = 0) : dimH (planeScalarProjection θ '' E) = 0 := by
  exact le_antisymm ((dimH_planeScalarProjection_le θ E).trans ((min_le_right _ _).trans_eq hE))
    (zero_le _)

private theorem measurable_planeProjectionEnergy (μ : Measure ProjectionPlane) [IsFiniteMeasure μ]
    (t : ℝ) : Measurable (fun θ => rieszEnergy (planeProjectionMeasure μ θ) t) := by
  simp only [rieszEnergy_planeProjectionMeasure_eq_prod]
  exact (measurable_projectedRieszPairKernel t).lintegral_prod_right'

/-- At one fixed exponent below one, finite original energy gives finite energy
of the actual projected measure in almost every direction of the half-period.

Math Workspace anchor: h-9031c58b448666db
-/
theorem planeProjectionEnergy_ae_lt_top (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) (hEnergy : rieszEnergy μ t < ∞) :
    ∀ᵐ θ ∂volume.restrict (Ico (0 : ℝ) Real.pi), rieszEnergy (planeProjectionMeasure μ θ) t < ∞ := by
  let ρ := volume.restrict (Ico (0 : ℝ) Real.pi)
  have hNormalized : (ENNReal.ofReal Real.pi)⁻¹ *
      (∫⁻ θ, rieszEnergy (planeProjectionMeasure μ θ) t ∂ρ) < ∞ := by
    rw [show (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ θ, rieszEnergy (planeProjectionMeasure μ θ) t ∂ρ) =
        projectionAngularConstant t * rieszEnergy μ t from rieszEnergy_projection_average μ ht ht₁]
    exact ENNReal.mul_lt_top (projectionAngularConstant_pos_lt_top ht ht₁).2 hEnergy
  refine ae_lt_top (measurable_planeProjectionEnergy μ t) (fun h => ?_)
  rw [h, ENNReal.mul_top (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne'] at hNormalized
  exact lt_irrefl _ hNormalized

/-- Finite energy of a probability on the compact source gives the corresponding
projected lower dimension in almost every direction, through its true pushforward.

Math Workspace anchor: h-9031c58b448666db
-/
theorem dimH_planeScalarProjection_ae_ge_of_rieszEnergy
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : IsCompact E) (hSupport : μ Eᶜ = 0)
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) (hEnergy : rieszEnergy μ t < ∞) :
    ∀ᵐ θ ∂volume.restrict (Ico (0 : ℝ) Real.pi), ENNReal.ofReal t ≤ dimH (planeScalarProjection θ '' E) := by
  filter_upwards [planeProjectionEnergy_ae_lt_top μ ht ht₁ hEnergy] with θ hθ
  let ν := planeProjectionMeasure μ θ
  let F := planeScalarProjection θ '' E
  have hP : Continuous (planeScalarProjection θ) := (planeScalarProjection_lipschitzWith θ).continuous
  have hF : MeasurableSet F := (hE.image hP).isClosed.measurableSet
  letI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (μ := μ) hP.measurable.aemeasurable
  have hν : ν Fᶜ = 0 := by
    change μ.map (planeScalarProjection θ) Fᶜ = 0
    rw [Measure.map_apply hP.measurable hF.compl]
    refine le_antisymm ((measure_mono ?_).trans_eq hSupport) (zero_le _)
    intro p hp hpE
    exact hp ⟨p,hpE,rfl⟩
  have hNonzero : ν ≠ 0 := Measure.measure_univ_ne_zero.mp (by rw [measure_univ]; exact one_ne_zero)
  exact (hausdorffMeasure_pos_and_le_dimH_of_finite_rieszEnergy ν hF hν hNonzero ht hθ).2

/-- For an arbitrary compact nonempty Euclidean planar set, the genuine scalar
orthogonal projection has dimension equal to the smaller of one and the source
dimension for Lebesgue almost every angle in the actual half-period.

Math Workspace anchor: h-9031c58b448666db
-/
theorem dimH_compact_planeScalarProjection_ae {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : IsCompact E) (_hNonempty : E.Nonempty) :
    ∀ᵐ θ ∂volume.restrict (Ico (0 : ℝ) Real.pi),
      dimH (planeScalarProjection θ '' E) = min 1 (dimH E) := by
  by_cases hZero : dimH E = 0
  · simp only [hZero, min_eq_right (zero_le _)]
    exact ae_of_all _ (fun θ => dimH_planeScalarProjection_eq_zero θ hZero)
  · let D := min (1 : ℝ≥0∞) (dimH E)
    have hCountable : ∀ᵐ θ ∂volume.restrict (Ico (0 : ℝ) Real.pi),
        ∀ q : ℚ, 0 < (q : ℝ) → ENNReal.ofReal (q : ℝ) < D →
          ENNReal.ofReal (q : ℝ) ≤ dimH (planeScalarProjection θ '' E) := by
      refine ae_all_iff.2 fun q => ?_
      by_cases hq : 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < D
      · obtain ⟨ν,hν,hEnergy⟩ := exists_compact_probability_finite_rieszEnergy
          (by decide : 0 < (2 : ℕ)) hE hq.1 (hq.2.trans_le (min_le_right _ _))
        have hBelowOne : (q : ℝ) < 1 := by
          apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
          rw [ENNReal.ofReal_one]
          exact hq.2.trans_le (min_le_left _ _)
        filter_upwards [dimH_planeScalarProjection_ae_ge_of_rieszEnergy (ν : Measure ProjectionPlane)
          hE hν hq.1 hBelowOne hEnergy] with θ hθ _ _
        exact hθ
      · exact ae_of_all _ fun _ h₁ h₂ => (hq ⟨h₁,h₂⟩).elim
    filter_upwards [hCountable] with θ hθ
    apply le_antisymm (dimH_planeScalarProjection_le θ E)
    apply le_of_not_gt
    intro hStrict
    obtain ⟨q, -, hLower, hUpper⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hStrict
    have hBelow : dimH (planeScalarProjection θ '' E) < ENNReal.ofReal (q : ℝ) := hLower
    have hPos : 0 < (q : ℝ) := ENNReal.ofReal_pos.mp ((zero_le _).trans_lt hBelow)
    exact hBelow.not_ge (hθ q hPos hUpper)

end MathLibrary.GeometricMeasureTheory
