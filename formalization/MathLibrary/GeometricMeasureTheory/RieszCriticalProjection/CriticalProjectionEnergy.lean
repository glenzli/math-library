import MathLibrary.GeometricMeasureTheory.RieszProjection.RieszProjectionAverage
import MathLibrary.GeometricMeasureTheory.RieszBallCounting.RieszBallEnergyBound
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

private abbrev PlanarEuclideanSpace := EuclideanSpace ℝ (Fin 2)

/-- The inverse cosine power dominates the inverse power of the angular distance
to its zero in the middle of a period.

Math Workspace anchor: h-2badfc2094961dde
-/
theorem projectionAngleFactor_ge_midpoint_power {t θ : ℝ} (ht : 0 ≤ t)
    (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    ENNReal.ofReal |θ - Real.pi / 2| ^ (-t) ≤ projectionAngleFactor t θ := by
  rw [projectionAngleFactor, abs_cos_eq_sin_abs_sub_pi_div_two hθ,
    ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Real.sin_le (abs_nonneg _))) ht)

private theorem lintegral_inverse_power_Ioc_eq_top {t b : ℝ} (ht : 1 ≤ t) (hb : 0 < b) :
    ∫⁻ r in Ioc (0 : ℝ) b, ENNReal.ofReal r ^ (-t) = ∞ := by
  have hcongr :
      (∫⁻ r in Ioc (0 : ℝ) b, ENNReal.ofReal r ^ (-t)) =
      ∫⁻ r in Ioc (0 : ℝ) b, ENNReal.ofReal (r ^ (-t)) :=
    setLIntegral_congr_fun measurableSet_Ioc (fun _ hr => ENNReal.ofReal_rpow_of_pos hr.1)
  rw [hcongr]
  by_contra hfinite
  have hmeas : ContinuousOn (fun r : ℝ => r ^ (-t)) (Ioc (0 : ℝ) b) :=
    continuousOn_id.rpow_const (fun _ hr => Or.inl hr.1.ne')
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) b)] (fun r : ℝ => r ^ (-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact Real.rpow_nonneg hr.1.le _
  have hi : IntegrableOn (fun r : ℝ => r ^ (-t)) (Ioc (0 : ℝ) b) :=
    ⟨hmeas.aestronglyMeasurable measurableSet_Ioc,
      (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_top_iff_ne_top.mpr hfinite)⟩
  have hgood := (intervalIntegral.integrableOn_Ioo_rpow_iff hb).mp
    (hi.mono_set Ioo_subset_Ioc_self : IntegrableOn (fun r : ℝ => r ^ (-t)) (Ioo 0 b))
  linarith

/-- The real angle integral of the extended cosine inverse power is infinite
throughout the range `1 ≤ t`.

Math Workspace anchor: h-2badfc2094961dde
-/
theorem projectionAngleFactor_lintegral_eq_top {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ θ in Icc (0 : ℝ) Real.pi, projectionAngleFactor t θ = ∞ := by
  let b := Real.pi / 2
  let f (r : ℝ) := ENNReal.ofReal r ^ (-t)
  have hb : 0 < b := Real.pi_div_two_pos
  have hbπ : b ≤ Real.pi := half_le_self Real.pi_pos.le
  have hf : Measurable f :=
    ENNReal.continuous_rpow_const.measurable.comp ENNReal.continuous_ofReal.measurable
  have hpre : (fun θ : ℝ => b - θ) ⁻¹' Ioc (0 : ℝ) b = Ico (0 : ℝ) b := by
    ext θ
    change (0 < b - θ ∧ b - θ ≤ b) ↔ (0 ≤ θ ∧ θ < b)
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  have hreflect := ((volume : Measure ℝ).measurePreserving_sub_left b).setLIntegral_comp_preimage
    (s := Ioc (0 : ℝ) b) measurableSet_Ioc hf
  rw [hpre] at hreflect
  have hs : Ico (0 : ℝ) b ⊆ Icc 0 Real.pi := fun _ hθ => ⟨hθ.1, hθ.2.le.trans hbπ⟩
  apply top_unique
  calc
    ∞ = ∫⁻ r in Ioc (0 : ℝ) b, f r := (lintegral_inverse_power_Ioc_eq_top ht hb).symm
    _ = ∫⁻ θ in Ico (0 : ℝ) b, f (b - θ) := hreflect.symm
    _ ≤ ∫⁻ θ in Ico (0 : ℝ) b, projectionAngleFactor t θ := by
      apply setLIntegral_mono' measurableSet_Ico
      intro θ hθ
      have heq : |θ - Real.pi / 2| = b - θ := by
        change |θ - b| = b - θ
        rw [abs_of_nonpos (sub_nonpos.mpr hθ.2.le), neg_sub]
      have hh := projectionAngleFactor_ge_midpoint_power (zero_le_one.trans ht)
        (show θ ∈ Icc (0 : ℝ) Real.pi from ⟨hθ.1, hθ.2.le.trans hbπ⟩)
      rwa [heq] at hh
    _ ≤ _ := lintegral_mono_set hs

/-- The actual displacement kernel factors after integrating over the full
angular period, including for exponents at or above the critical value.

Math Workspace anchor: h-2badfc2094961dde
-/
theorem projectedRieszKernel_lintegral_eq_mul_angleFactor (t : ℝ) (w : PlanarEuclideanSpace) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, projectedRieszKernel t θ w) =
      ENNReal.ofReal ‖w‖ ^ (-t) *
        (∫⁻ θ in Icc (0 : ℝ) Real.pi, projectionAngleFactor t θ) := by
  obtain ⟨φ, -, hpolar⟩ := exists_planeScalarProjection_polar w
  have hfactor (θ : ℝ) : projectedRieszKernel t θ w =
      ENNReal.ofReal ‖w‖ ^ (-t) * projectionAngleFactor t (θ - φ) := by
    rw [projectedRieszKernel, hpolar, abs_mul, abs_of_nonneg (norm_nonneg w),
      ENNReal.ofReal_mul (norm_nonneg w),
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      projectionAngleFactor]
  have hmeas : Measurable (fun θ : ℝ => projectionAngleFactor t (θ - φ)) :=
    (measurable_projectionAngleFactor t).comp (continuous_id.sub continuous_const).measurable
  simp_rw [← restrict_Ico_eq_restrict_Icc, hfactor]
  rw [lintegral_const_mul _ hmeas]
  simp_rw [sub_eq_add_neg, projectionAngleFactor_lintegral_shift]

/-- Each nonzero displacement has infinite angular kernel integral if `1 ≤ t`.

Math Workspace anchor: h-2badfc2094961dde
-/
theorem projectedRieszKernel_lintegral_eq_top {t : ℝ} (ht : 1 ≤ t)
    {w : PlanarEuclideanSpace} (hw : w ≠ 0) :
    ∫⁻ θ in Icc (0 : ℝ) Real.pi, projectedRieszKernel t θ w = ∞ := by
  have hpos : 0 < ENNReal.ofReal ‖w‖ ^ (-t) :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hw)) ENNReal.ofReal_ne_top
  rw [projectedRieszKernel_lintegral_eq_mul_angleFactor, projectionAngleFactor_lintegral_eq_top ht,
    ENNReal.mul_top hpos.ne']

/-- For an atomless planar measure, the product diagonal has zero mass and
its complement has the full squared product mass.

Math Workspace anchor: h-2badfc2094961dde
-/
theorem planarRiesz_prod_diagonal_offDiagonal (μ : Measure PlanarEuclideanSpace)
    [IsFiniteMeasure μ] [NoAtoms μ] :
    (μ.prod μ) (diagonal PlanarEuclideanSpace) = 0 ∧
      (μ.prod μ) (diagonal PlanarEuclideanSpace)ᶜ = (μ univ) ^ 2 := by
  have hdiagonal : (μ.prod μ) (diagonal PlanarEuclideanSpace) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have hf (x : PlanarEuclideanSpace) : Prod.mk x ⁻¹' diagonal PlanarEuclideanSpace = {x} := by
      ext y
      simp [diagonal, eq_comm]
    simp [hf]
  refine ⟨hdiagonal, ?_⟩
  rw [measure_compl measurableSet_diagonal (by rw [hdiagonal]; exact ENNReal.zero_ne_top), hdiagonal,
    tsub_zero, ← univ_prod_univ, Measure.prod_prod, pow_two]

/-- For every finite nonzero atomless Borel measure on the Euclidean plane,
the integral of the actual projected Riesz energies is infinite at `1 ≤ t`.

Math Workspace anchor: h-6c571e8d5232ed49
-/
theorem rieszEnergy_planeProjection_lintegral_eq_top (μ : Measure PlanarEuclideanSpace)
    [IsFiniteMeasure μ] [NoAtoms μ] (hμ : μ ≠ 0) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ θ in Icc (0 : ℝ) Real.pi, rieszEnergy (planeProjectionMeasure μ θ) t = ∞ := by
  let g (θ : ℝ) (z : PlanarEuclideanSpace × PlanarEuclideanSpace) :=
    projectedRieszKernel t θ (z.1 - z.2)
  have hg : Measurable (Function.uncurry g) := measurable_projectedRieszPairKernel t
  have hmass : μ univ ≠ 0 := fun h => hμ (Measure.measure_univ_eq_zero.mp h)
  have hoff : ∀ᵐ z : PlanarEuclideanSpace × PlanarEuclideanSpace ∂μ.prod μ, z.1 ≠ z.2 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using (planarRiesz_prod_diagonal_offDiagonal μ).1
  calc
    _ = ∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ z, g θ z ∂μ.prod μ :=
      lintegral_congr (fun θ => rieszEnergy_planeProjectionMeasure_eq_prod μ θ t)
    _ = ∫⁻ z, (∫⁻ θ in Icc (0 : ℝ) Real.pi, g θ z) ∂μ.prod μ :=
      lintegral_lintegral_swap (f := g) hg.aemeasurable
    _ = ∫⁻ _ : PlanarEuclideanSpace × PlanarEuclideanSpace, (∞ : ℝ≥0∞) ∂μ.prod μ := by
      apply lintegral_congr_ae
      filter_upwards [hoff] with z hz
      exact projectedRieszKernel_lintegral_eq_top ht (sub_ne_zero.mpr hz)
    _ = ∞ := by
      rw [lintegral_const, ← univ_prod_univ, Measure.prod_prod,
        ENNReal.top_mul (mul_ne_zero hmass hmass)]

/-- Dividing the total angle integral by the positive length of the angle
interval gives the same infinite uniform direction average.

Math Workspace anchor: h-6c571e8d5232ed49
-/
theorem rieszEnergy_planeProjection_average_eq_top (μ : Measure PlanarEuclideanSpace)
    [IsFiniteMeasure μ] [NoAtoms μ] (hμ : μ ≠ 0) {t : ℝ} (ht : 1 ≤ t) :
    (ENNReal.ofReal Real.pi)⁻¹ *
      (∫⁻ θ in Ico (0 : ℝ) Real.pi, rieszEnergy (planeProjectionMeasure μ θ) t) = ∞ := by
  rw [restrict_Ico_eq_restrict_Icc, rieszEnergy_planeProjection_lintegral_eq_top μ hμ ht,
    ENNReal.mul_top (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne']

/-- Area measure restricted to the actual unit disk and divided by its area.

Math Workspace anchor: h-6c571e8d5232ed49
-/
noncomputable def unitDiskAreaProbability : Measure PlanarEuclideanSpace :=
  (ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (closedBall 0 1)

instance instIsProbabilityMeasureUnitDiskAreaProbability : IsProbabilityMeasure unitDiskAreaProbability where
  measure_univ := by
    rw [unitDiskAreaProbability, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top

instance instNoAtomsUnitDiskAreaProbability : NoAtoms unitDiskAreaProbability where
  measure_singleton x := by
    rw [unitDiskAreaProbability, Measure.smul_apply, smul_eq_mul, measure_singleton, mul_zero]

/-- The open and closed conventions for the disk give identical area measures.

Math Workspace anchor: h-2badfc2094961dde
-/
theorem unitDiskAreaProbability_eq_open :
    unitDiskAreaProbability =
      (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure PlanarEuclideanSpace).restrict (ball 0 1) := by
  unfold unitDiskAreaProbability
  congr 1
  refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
  · rw [closedBall_diff_ball]
    exact Measure.addHaar_sphere volume (0 : PlanarEuclideanSpace) 1
  · rw [diff_eq_empty.mpr ball_subset_closedBall, measure_empty]

/-- Every Euclidean closed ball has normalized area at most the square of its radius.

Math Workspace anchor: h-2badfc2094961dde
-/
theorem unitDiskAreaProbability_closedBall_le (x : PlanarEuclideanSpace) {r : ℝ} (hr : 0 ≤ r) :
    unitDiskAreaProbability (closedBall x r) ≤ ENNReal.ofReal (r ^ 2) := by
  let c := ENNReal.ofReal Real.pi
  calc
    _ ≤ c⁻¹ * volume (closedBall x r) := by
      rw [unitDiskAreaProbability, Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self _) (zero_le _)
    _ = _ := by
      rw [EuclideanSpace.volume_closedBall_fin_two]
      change c⁻¹ * (ENNReal.ofReal r ^ 2 * c) = ENNReal.ofReal (r ^ 2)
      rw [mul_comm (ENNReal.ofReal r ^ 2) c, ENNReal.inv_mul_cancel_left
        (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top, ENNReal.ofReal_pow hr]

/-- The true disk measure has finite planar one-energy, while its projected
one-energy has infinite uniform direction average.

Math Workspace anchor: h-6c571e8d5232ed49
-/
theorem unitDiskAreaProbability_oneEnergy_finite_projectionAverage_eq_top :
    rieszEnergy unitDiskAreaProbability 1 < ∞ ∧
      (∫⁻ θ in Icc (0 : ℝ) Real.pi, rieszEnergy (planeProjectionMeasure unitDiskAreaProbability θ) 1) = ∞ ∧
      (ENNReal.ofReal Real.pi)⁻¹ *
        (∫⁻ θ in Ico (0 : ℝ) Real.pi, rieszEnergy (planeProjectionMeasure unitDiskAreaProbability θ) 1) = ∞ := by
  have hball (x : PlanarEuclideanSpace) (r : ℝ) (hr : 0 < r) (_ : r ≤ 1) :
      unitDiskAreaProbability (closedBall x r) ≤ ENNReal.ofReal (1 * r ^ (2 : ℝ)) := by
    simpa only [one_mul, Real.rpow_two] using unitDiskAreaProbability_closedBall_le x hr.le
  have henergy := rieszEnergy_le_of_closedBall_growth unitDiskAreaProbability
    zero_lt_one (by norm_num : (1 : ℝ) < 2) hball
  have hmass : unitDiskAreaProbability univ = 1 := measure_univ
  have hnonzero : unitDiskAreaProbability ≠ 0 := by
    intro hz
    simp [hz] at hmass
  constructor
  · have hbound : rieszEnergy unitDiskAreaProbability 1 ≤ (2 : ℝ≥0∞) := by
      simpa [hmass, show (2 : ℝ) - 1 = 1 by norm_num, one_add_one_eq_two] using henergy
    exact hbound.trans_lt (by norm_num)
  · exact ⟨rieszEnergy_planeProjection_lintegral_eq_top unitDiskAreaProbability hnonzero le_rfl,
      rieszEnergy_planeProjection_average_eq_top unitDiskAreaProbability hnonzero le_rfl⟩

end MathLibrary.GeometricMeasureTheory
