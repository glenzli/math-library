import MathLibrary.GeometricMeasureTheory.RieszProjection.PlanarScalarProjection
import MathLibrary.GeometricMeasureTheory.RieszProjection.ProjectionAngleIntegral
import MathLibrary.GeometricMeasureTheory.Riesz.RieszEnergy

open Function MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The extended inverse power of the absolute scalar projection of a displacement.

Math Workspace anchor: h-9e3eddde9d581b15
-/
noncomputable def projectedRieszKernel (t θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ENNReal.ofReal |planeScalarProjection θ w| ^ (-t)

/-- The projected measure is the actual pushforward by scalar Euclidean projection.

Math Workspace anchor: h-9e3eddde9d581b15
-/
noncomputable def planeProjectionMeasure (μ : Measure (EuclideanSpace ℝ (Fin 2))) (θ : ℝ) : Measure ℝ :=
  μ.map (planeScalarProjection θ)

private theorem continuous_projectedRieszKernel (t : ℝ) :
    Continuous (fun p : ℝ × Plane => projectedRieszKernel t p.1 p.2) :=
  (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).comp continuous_planeScalarProjection.abs

/-- Joint Borel measurability retains the value infinity at every zero projected displacement.

Math Workspace anchor: h-9e3eddde9d581b15
-/
theorem measurable_projectedRieszPairKernel (t : ℝ) :
    Measurable (fun p : ℝ × (Plane × Plane) => projectedRieszKernel t p.1 (p.2.1-p.2.2)) := by
  have hSub : Continuous (fun p : ℝ × (Plane × Plane) => p.2.1 - p.2.2) :=
    continuous_snd.fst.sub continuous_snd.snd
  have hPair : Continuous (fun p : ℝ × (Plane × Plane) => (p.1, p.2.1 - p.2.2)) :=
    continuous_fst.prodMk hSub
  have hComp : Continuous ((fun w : ℝ × Plane => projectedRieszKernel t w.1 w.2) ∘
      (fun p : ℝ × (Plane × Plane) => (p.1, p.2.1-p.2.2))) := (continuous_projectedRieszKernel t).comp hPair
  exact hComp.measurable

/-- For a zero displacement the angular average of the kernel is infinity.

Math Workspace anchor: h-9e3eddde9d581b15
-/
theorem projectedRieszKernel_zero_average {t : ℝ} (ht : 0 < t) :
    (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ θ in Ico (0 : ℝ) Real.pi, projectedRieszKernel t θ 0 = ∞ := by
  have hKernel (θ : ℝ) : projectedRieszKernel t θ (0 : Plane) = ∞ := by
    simp [projectedRieszKernel, planeScalarProjection, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr ht)]
  simp_rw [hKernel]
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
    ENNReal.top_mul (ENNReal.ofReal_pos.mpr Real.pi_pos).ne',
    ENNReal.mul_top (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne']

/-- Angular averaging of the actual projection kernel gives the Euclidean inverse power,
with the same equality on the diagonal in the extended nonnegative reals.

Math Workspace anchor: h-9e3eddde9d581b15
-/
theorem projectedRieszKernel_average {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ θ in Ico (0 : ℝ) Real.pi, projectedRieszKernel t θ w =
      projectionAngularConstant t * ENNReal.ofReal ‖w‖ ^ (-t) := by
  by_cases hw : w = 0
  · subst w
    rw [projectedRieszKernel_zero_average ht, norm_zero, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr ht),
      ENNReal.mul_top (projectionAngularConstant_pos_lt_top ht ht₁).1.ne']
  · obtain ⟨φ, -, hPolar⟩ := exists_planeScalarProjection_polar w
    have hFactor (θ : ℝ) : projectedRieszKernel t θ w =
        ENNReal.ofReal ‖w‖ ^ (-t) * projectionAngleFactor t (θ-φ) := by
      rw [projectedRieszKernel, hPolar, abs_mul, abs_of_nonneg (norm_nonneg w),
        ENNReal.ofReal_mul (norm_nonneg w),
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, projectionAngleFactor]
    simp_rw [hFactor]
    have hShift : Measurable (fun θ : ℝ => projectionAngleFactor t (θ-φ)) :=
      (measurable_projectionAngleFactor t).comp (continuous_id.sub continuous_const).measurable
    rw [lintegral_const_mul _ hShift]
    simp_rw [sub_eq_add_neg, projectionAngleFactor_lintegral_shift]
    unfold projectionAngularConstant
    ac_rfl

/-- The energy of each projected measure is the integral of the projected difference kernel
against the original product measure.

Math Workspace anchor: h-9e3eddde9d581b15
-/
theorem rieszEnergy_planeProjectionMeasure_eq_prod (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    (θ t : ℝ) :
    rieszEnergy (planeProjectionMeasure μ θ) t =
      ∫⁻ z : Plane × Plane, projectedRieszKernel t θ (z.1-z.2) ∂μ.prod μ := by
  have hPair : Continuous (fun w : Plane => (θ, w)) := continuous_const.prodMk continuous_id
  have hf : Measurable (planeScalarProjection θ) := (continuous_planeScalarProjection.comp hPair).measurable
  rw [planeProjectionMeasure, rieszEnergy_eq_lintegral_prod, Measure.map_prod_map μ μ hf hf,
    lintegral_map (measurable_rieszKernel t) (hf.prodMap hf)]
  apply lintegral_congr
  intro z
  change rieszKernel t (planeScalarProjection θ z.1) (planeScalarProjection θ z.2) =
    projectedRieszKernel t θ (z.1-z.2)
  rw [rieszKernel, edist_dist, Real.dist_eq, projectedRieszKernel, planeScalarProjection_sub]

/-- The same pushforward identity in the original iterated-integral form.

Math Workspace anchor: h-9e3eddde9d581b15
-/
theorem rieszEnergy_planeProjectionMeasure_eq_iterated (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    (θ t : ℝ) :
    rieszEnergy (planeProjectionMeasure μ θ) t =
      ∫⁻ x, ∫⁻ y, projectedRieszKernel t θ (x-y) ∂μ ∂μ := by
  rw [rieszEnergy_planeProjectionMeasure_eq_prod μ θ t]
  have hSub : Continuous (fun z : Plane × Plane => z.1-z.2) := continuous_fst.sub continuous_snd
  have hPair : Continuous (fun z : Plane × Plane => (θ, z.1-z.2)) := continuous_const.prodMk hSub
  have hComp : Continuous ((fun w : ℝ × Plane => projectedRieszKernel t w.1 w.2) ∘
      (fun z : Plane × Plane => (θ, z.1-z.2))) := (continuous_projectedRieszKernel t).comp hPair
  have hKernel : Measurable (fun z : Plane × Plane => projectedRieszKernel t θ (z.1-z.2)) := hComp.measurable
  exact lintegral_prod _ hKernel.aemeasurable

/-- For a finite Borel measure on the Euclidean plane and (0<t<1), the uniform
direction average of the projected Riesz energies is exactly (c_t I_t(mu)).

Math Workspace anchor: h-9e3eddde9d581b15
-/
theorem rieszEnergy_projection_average (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ θ in Ico (0 : ℝ) Real.pi, rieszEnergy (planeProjectionMeasure μ θ) t =
      projectionAngularConstant t * rieszEnergy μ t := by
  let ρ := volume.restrict (Ico (0 : ℝ) Real.pi)
  let g (θ : ℝ) (z : Plane × Plane) := projectedRieszKernel t θ (z.1-z.2)
  let c := (ENNReal.ofReal Real.pi)⁻¹
  have hg : Measurable (uncurry g) := measurable_projectedRieszPairKernel t
  change c * (∫⁻ θ, rieszEnergy (planeProjectionMeasure μ θ) t ∂ρ) = _
  calc
    _ = c * (∫⁻ θ, ∫⁻ z, g θ z ∂μ.prod μ ∂ρ) := by
      congr 1
      exact lintegral_congr fun θ => rieszEnergy_planeProjectionMeasure_eq_prod μ θ t
    _ = c * (∫⁻ z, ∫⁻ θ, g θ z ∂ρ ∂μ.prod μ) :=
      congrArg (c * ·) (lintegral_lintegral_swap (f := g) hg.aemeasurable)
    _ = ∫⁻ z, c * (∫⁻ θ, g θ z ∂ρ) ∂μ.prod μ := (lintegral_const_mul _ hg.lintegral_prod_left').symm
    _ = ∫⁻ z : Plane × Plane, projectionAngularConstant t * rieszKernel t z.1 z.2 ∂μ.prod μ := by
      apply lintegral_congr
      intro z
      rw [rieszKernel, edist_dist, dist_eq_norm]
      exact projectedRieszKernel_average ht ht₁ (z.1-z.2)
    _ = _ := by
      rw [lintegral_const_mul _ (measurable_rieszKernel t), ← rieszEnergy_eq_lintegral_prod]

end MathLibrary.GeometricMeasureTheory
