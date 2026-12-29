import MathLibrary.GeometricMeasureTheory.SquaredRadiusBallLaw.SquaredRadiusBallPushforward

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Metric Set
open scoped ENNReal

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Squared radius of a uniformly distributed point in the actual
Euclidean ball, with total volume used for the normalization.

Math Workspace anchor: h-d6835dec9df097f3
-/
noncomputable def squaredRadiusUniformBallLaw (d : ℕ) (R : ℝ) : Measure ℝ :=
  Measure.map (@euclideanSquaredRadius d)
    (((volume : Measure 𝔼[d]) (ball 0 R))⁻¹ • (volume : Measure 𝔼[d]).restrict (ball 0 R))

/-- The original normalized density on its true squared-radius range.

Math Workspace anchor: h-d6835dec9df097f3
-/
noncomputable def squaredRadiusUniformBallDensity (d : ℕ) (R : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioo 0 (R^2)).indicator (fun t => ENNReal.ofReal ((d : ℝ)/(2*R^d) * t^((d : ℝ)/2-1)))

/-- The normalized squared-radius law is the exact Borel density from
the exercise, obtained from the coarea pushforward and sphere dilation.

Math Workspace anchor: h-09d8575ed450bfc4
-/
theorem squaredRadiusUniformBallLaw_eq_density (m : ℕ) {R : ℝ} (hR : 0 < R) :
    squaredRadiusUniformBallLaw (m+1) R =
      (volume : Measure ℝ).withDensity (squaredRadiusUniformBallDensity (m+1) R) := by
  let d := m+1
  let ω := (volume : Measure 𝔼[d]) (ball 0 1)
  let v := (volume : Measure 𝔼[d]) (ball 0 R)
  let σ := normalizedHausdorffMeasure m (sphere (0 : 𝔼[d]) 1)
  have hω0 : ω ≠ 0 := (isOpen_ball.measure_pos (volume : Measure 𝔼[d])
    ⟨0, mem_ball_self zero_lt_one⟩).ne'
  have hωFin : ω ≠ ∞ := measure_ball_lt_top.ne
  have hV : v = ENNReal.ofReal (R^d) * ω := by
    unfold v ω
    rw [Measure.addHaar_ball_of_pos _ _ hR, finrank_euclideanSpace, Fintype.card_fin]
  have hσ : σ = (d : ℝ≥0∞) * ω := normalizedHausdorffMeasure_unitSphere_eq_volume m
  have hPow : 0 < R^d := pow_pos hR _
  have hRatio : v⁻¹ * σ = ENNReal.ofReal ((d : ℝ)/R^d) := by
    rw [hV, hσ, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hPow).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    calc
      _ = ((d : ℝ≥0∞) * (ENNReal.ofReal (R^d))⁻¹) * (ω⁻¹ * ω) := by ac_rfl
      _ = _ := by
        rw [ENNReal.inv_mul_cancel hω0 hωFin, mul_one, ENNReal.ofReal_div_of_pos hPow,
          ENNReal.ofReal_natCast, div_eq_mul_inv]
  have hMeas : Measurable (fun t => σ * squaredRadiusDensityShape d R t) :=
    measurable_const.mul (measurable_squaredRadiusDensityShape d R)
  rw [squaredRadiusUniformBallLaw, Measure.map_smul, squaredRadiusBall_map_volume hR]
  change v⁻¹ • (volume : Measure ℝ).withDensity (fun t => σ * squaredRadiusDensityShape d R t) = _
  rw [← withDensity_smul v⁻¹ hMeas]
  congr 1
  funext t
  change v⁻¹ * (σ * squaredRadiusDensityShape d R t) = squaredRadiusUniformBallDensity d R t
  rw [← mul_assoc, hRatio, squaredRadiusDensityShape, squaredRadiusUniformBallDensity]
  by_cases ht : t ∈ Ioo 0 (R^2)
  · rw [indicator_of_mem ht, indicator_of_mem ht, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]

/-- The true normalized law has mass one, hence so does the density.

Math Workspace anchor: h-09d8575ed450bfc4
-/
theorem squaredRadiusUniformBallLaw_mass (m : ℕ) {R : ℝ} (hR : 0 < R) :
    squaredRadiusUniformBallLaw (m+1) R univ = 1 ∧
      (∫⁻ t, squaredRadiusUniformBallDensity (m+1) R t) = 1 := by
  have hMass : squaredRadiusUniformBallLaw (m+1) R univ = 1 := by
    rw [squaredRadiusUniformBallLaw, Measure.map_smul, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (euclideanSquaredRadius_contDiff (m+1)).continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (isOpen_ball.measure_pos (volume : Measure 𝔼[m+1])
      ⟨0, mem_ball_self hR⟩).ne' measure_ball_lt_top.ne
  refine ⟨hMass, ?_⟩
  rw [squaredRadiusUniformBallLaw_eq_density m hR, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hMass
  exact hMass

/-- There is no atom at squared radius zero.

Math Workspace anchor: h-09d8575ed450bfc4
-/
theorem squaredRadiusUniformBallLaw_zero (m : ℕ) {R : ℝ} (hR : 0 < R) :
    squaredRadiusUniformBallLaw (m+1) R {0} = 0 := by
  rw [squaredRadiusUniformBallLaw_eq_density m hR, withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_eq_zero.mpr (measure_singleton _), lintegral_zero_measure]

end MathLibrary.GeometricMeasureTheory
