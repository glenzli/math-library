import MathLibrary.GeometricMeasureTheory.CantorProductDirections.CantorSquareCover
import MathLibrary.GeometricMeasureTheory.CantorProductDirections.CantorSquareMeasure
import MathLibrary.GeometricMeasureTheory.RieszProjection.RieszProjectionAverage
import MathLibrary.GeometricMeasureTheory.RieszBallCounting.RieszBallEnergyBound
import MathLibrary.GeometricMeasureTheory.Riesz.RieszEnergyDimension

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace MathLibrary.GeometricMeasureTheory

/-- The genuine product measure has finite energy below its ball growth exponent.
In particular, every positive exponent below one is admissible for direction averaging.

Math Workspace anchor: h-13dd066e1e3c4165
-/
theorem cantorSquareProbability_rieszEnergy_lt_top {t : ℝ} (ht : 0 < t)
    (hlt : t < 2 * cantorCriticalExponent) :
    rieszEnergy cantorSquareProbability t < ∞ := by
  have h := rieszEnergy_le_of_closedBall_growth cantorSquareProbability ht hlt
    (fun x _ hr _ => cantorSquareProbability_closedBall_growth x hr)
  exact h.trans_lt (ENNReal.add_lt_top.mpr ⟨
    ENNReal.div_lt_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) (measure_ne_top _ _))
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne',
    ENNReal.pow_lt_top (measure_lt_top _ _)⟩)

private theorem measurable_cantorSquare_projectedEnergy (t : ℝ) :
    Measurable (fun θ => rieszEnergy (planeProjectionMeasure cantorSquareProbability θ) t) := by
  simp only [rieszEnergy_planeProjectionMeasure_eq_prod]
  exact (measurable_projectedRieszPairKernel t).lintegral_prod_right'

/-- Actual pushforward energy is finite for almost every angle at each fixed
exponent below one. This uses the exact normalized direction average.

Math Workspace anchor: h-13dd066e1e3c4165
-/
theorem cantorSquare_projectedEnergy_ae_lt_top {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    ∀ᵐ θ ∂volume.restrict (Ico (0 : ℝ) Real.pi),
      rieszEnergy (planeProjectionMeasure cantorSquareProbability θ) t < ∞ := by
  let ρ := volume.restrict (Ico (0 : ℝ) Real.pi)
  have hMean : (ENNReal.ofReal Real.pi)⁻¹ *
      (∫⁻ θ, rieszEnergy (planeProjectionMeasure cantorSquareProbability θ) t ∂ρ) < ∞ := by
    rw [show (ENNReal.ofReal Real.pi)⁻¹ *
        (∫⁻ θ, rieszEnergy (planeProjectionMeasure cantorSquareProbability θ) t ∂ρ) =
          projectionAngularConstant t * rieszEnergy cantorSquareProbability t from
      rieszEnergy_projection_average cantorSquareProbability ht ht₁]
    exact ENNReal.mul_lt_top (projectionAngularConstant_pos_lt_top ht ht₁).2
      (cantorSquareProbability_rieszEnergy_lt_top ht (ht₁.trans cantorSquare_exponent_comparisons.2))
  exact ae_lt_top (measurable_cantorSquare_projectedEnergy t) (fun h => by
    rw [h, ENNReal.mul_top (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne'] at hMean
    exact lt_irrefl _ hMean)

private theorem cantorSquare_projection_dim_lower_of_energy {t θ : ℝ} (ht : 0 < t)
    (hEnergy : rieszEnergy (planeProjectionMeasure cantorSquareProbability θ) t < ∞) :
    ENNReal.ofReal t ≤ dimH (planeScalarProjection θ '' cantorSquare) := by
  let ν := planeProjectionMeasure cantorSquareProbability θ
  let F := planeScalarProjection θ '' cantorSquare
  have hP : Continuous (planeScalarProjection θ) := by
    have hCoord (i : Fin 2) : Continuous (fun w : EuclideanSpace ℝ (Fin 2) => w i) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
    rw [show planeScalarProjection θ = fun w : EuclideanSpace ℝ (Fin 2) =>
      w 0 * Real.cos θ + w 1 * Real.sin θ from funext (planeScalarProjection_eq_coordinates θ)]
    exact ((hCoord 0).mul continuous_const).add ((hCoord 1).mul continuous_const)
  have hF : MeasurableSet F := (cantorSquare_isCompact.image hP).isClosed.measurableSet
  letI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (μ := cantorSquareProbability) hP.measurable.aemeasurable
  have hSupport : ν Fᶜ = 0 := by
    change cantorSquareProbability.map (planeScalarProjection θ) Fᶜ = 0
    rw [Measure.map_apply hP.measurable hF.compl]
    refine le_antisymm ((measure_mono ?_).trans_eq cantorSquareProbability_compl) (zero_le _)
    intro p hp hCantor
    exact hp ⟨p,hCantor,rfl⟩
  have hNonzero : ν ≠ 0 := Measure.measure_univ_ne_zero.mp (by rw [measure_univ]; exact one_ne_zero)
  exact (hausdorffMeasure_pos_and_le_dimH_of_finite_rieszEnergy ν hF hSupport hNonzero ht hEnergy).2

/-- In almost every direction in the actual half-period of angles, the
Hausdorff dimension of the scalar projection is one.

Math Workspace anchor: h-13dd066e1e3c4165
-/
theorem cantorSquare_projection_dimension_ae :
    ∀ᵐ θ ∂volume.restrict (Ico (0 : ℝ) Real.pi),
      dimH (planeScalarProjection θ '' cantorSquare) = 1 := by
  let a (n : ℕ) : ℝ := 1 - 1/((n : ℝ)+2)
  have hDen (n : ℕ) : (1 : ℝ) < (n : ℝ)+2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hPos (n : ℕ) : 0 < a n := sub_pos.mpr ((div_lt_one ((zero_lt_one : (0 : ℝ) < 1).trans (hDen n))).mpr (hDen n))
  have hSmall (n : ℕ) : a n < 1 := sub_lt_self _ (by positivity)
  have hAll : ∀ᵐ θ ∂volume.restrict (Ico (0 : ℝ) Real.pi),
      ∀ n : ℕ, rieszEnergy (planeProjectionMeasure cantorSquareProbability θ) (a n) < ∞ :=
    ae_all_iff.2 fun n => cantorSquare_projectedEnergy_ae_lt_top (hPos n) (hSmall n)
  have hInv : Tendsto (fun n : ℕ => 1/((n : ℝ)+2)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using
      ((tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hLim : Tendsto (fun n : ℕ => ENNReal.ofReal (a n)) atTop (𝓝 1) := by
    have hReal : Tendsto a atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hInv)
    simpa only [ENNReal.ofReal_one] using (ENNReal.continuous_ofReal.tendsto 1).comp hReal
  filter_upwards [hAll] with θ hθ
  apply le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)
  exact le_of_tendsto hLim (Eventually.of_forall fun n =>
    cantorSquare_projection_dim_lower_of_energy (hPos n) (hθ n))

/-- The actual Cantor square has dimension (2s>1), both coordinate
projections have dimension (s<1), and almost every direction has dimension one.

Math Workspace anchor: h-13dd066e1e3c4165
-/
theorem cantorSquare_dimension_and_projections :
    dimH cantorSquare = ENNReal.ofReal (2 * cantorCriticalExponent) ∧
    1 < dimH cantorSquare ∧
    dimH (planeScalarProjection 0 '' cantorSquare) = ENNReal.ofReal cantorCriticalExponent ∧
    dimH (planeScalarProjection (Real.pi/2) '' cantorSquare) = ENNReal.ofReal cantorCriticalExponent ∧
    ENNReal.ofReal cantorCriticalExponent < 1 ∧
    (∀ᵐ θ ∂volume.restrict (Ico (0 : ℝ) Real.pi), dimH (planeScalarProjection θ '' cantorSquare) = 1) := by
  have hDim := le_antisymm cantorSquare_dim_upper cantorSquare_dim_lower
  have hGT : (1 : ℝ≥0∞) < dimH cantorSquare := by
    rw [hDim, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans cantorSquare_exponent_comparisons.2)).mpr
      cantorSquare_exponent_comparisons.2
  exact ⟨hDim,hGT,cantorSquare_axis_dimensions.1,cantorSquare_axis_dimensions.2.1,
    cantorSquare_axis_dimensions.2.2,cantorSquare_projection_dimension_ae⟩

end MathLibrary.GeometricMeasureTheory
