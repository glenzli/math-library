import MathLibrary.GeometricMeasureTheory.VectorCoareaCylinder.VectorCoareaCylinderGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis MeasureTheory Metric Set
open scoped ENNReal

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

noncomputable section

private def planeCartesian : 𝔼[2] ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem planeCartesian_preserves_volume :
    MeasurePreserving planeCartesian (volume : Measure 𝔼[2]) (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private def cartesianDisk : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < 1}

private theorem cartesianDisk_measurable : MeasurableSet cartesianDisk :=
  (isOpen_lt (show Continuous (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) by fun_prop)
    continuous_const).measurableSet

private theorem planeCartesian_normSq (p : 𝔼[2]) :
    (planeCartesian p).1 ^ 2 + (planeCartesian p).2 ^ 2 = ‖p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private theorem nonneg_lt_one_iff_sq {s : ℝ} (hs : 0 ≤ s) : s < 1 ↔ s ^ 2 < 1 := by
  simpa only [one_pow] using (sq_lt_sq₀ hs zero_le_one).symm

private theorem planeCartesian_disk_preimage :
    planeCartesian ⁻¹' cartesianDisk = ball 0 1 := by
  ext p
  change ((planeCartesian p).1 ^ 2 + (planeCartesian p).2 ^ 2 < 1) ↔ _
  rw [planeCartesian_normSq, mem_ball, dist_zero_right, nonneg_lt_one_iff_sq (norm_nonneg p)]

private theorem integral_one_Ioo {a b : ℝ} (h : a ≤ b) :
    (∫ _x in Ioo a b, (1 : ℝ)) = b - a := by
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

private theorem radial_square_integral :
    (∫ r in Ioo (0 : ℝ) 1, 2 * r ^ (2 : ℕ)) = 2 / 3 := by
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  norm_num

private theorem cartesianDisk_polar_integral :
    (∫ q in cartesianDisk, 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) = 4 * Real.pi / 3 := by
  let angles := Ioo (-Real.pi) Real.pi
  let polarRectangle : Set (ℝ × ℝ) := Ioi 0 ×ˢ angles
  let unitPolarRectangle : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ angles
  have hRectangle : MeasurableSet polarRectangle := measurableSet_Ioi.prod measurableSet_Ioo
  have hUnit : MeasurableSet unitPolarRectangle := measurableSet_Ioo.prod measurableSet_Ioo
  have hSubset : unitPolarRectangle ⊆ polarRectangle :=
    fun _ h => ⟨h.1.1, h.2⟩
  have hPullback (q : ℝ × ℝ) (hq : q ∈ polarRectangle) :
      q.1 • (cartesianDisk.indicator (fun p => 2 * Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) (polarCoord.symm q) =
        unitPolarRectangle.indicator (fun p => 2 * p.1 ^ (2 : ℕ)) q := by
    have hr : 0 < q.1 := hq.1
    have hSq : (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 = q.1 ^ 2 := by
      change (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = _
      calc
        _ = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
        _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hDisk : polarCoord.symm q ∈ cartesianDisk ↔ q.1 < 1 := by
      change (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 < 1 ↔ _
      rw [hSq, ← nonneg_lt_one_iff_sq hr.le]
    by_cases hSmall : q.1 < 1
    · have hMem : q ∈ unitPolarRectangle := ⟨⟨hr, hSmall⟩, hq.2⟩
      rw [indicator_of_mem (hDisk.2 hSmall), indicator_of_mem hMem, smul_eq_mul, hSq, Real.sqrt_sq hr.le]
      ring
    · have hNotMem : q ∉ unitPolarRectangle := fun h => hSmall h.1.2
      rw [indicator_of_notMem (mt hDisk.1 hSmall), indicator_of_notMem hNotMem, smul_zero]
  have hPolar := integral_comp_polarCoord_symm
    (cartesianDisk.indicator (fun q => 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)))
  rw [integral_indicator cartesianDisk_measurable, polarCoord_target] at hPolar
  have hAngleVolume : (∫ _θ in angles, (1 : ℝ)) = 2 * Real.pi := by
    rw [show angles = Ioo (-Real.pi) Real.pi by rfl, integral_one_Ioo (by linarith [Real.pi_pos])]
    ring
  calc
    _ = ∫ q in polarRectangle, q.1 •
        (cartesianDisk.indicator (fun p => 2 * Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) (polarCoord.symm q) :=
      hPolar.symm
    _ = ∫ q in polarRectangle, unitPolarRectangle.indicator (fun p => 2 * p.1 ^ (2 : ℕ)) q :=
      setIntegral_congr_fun hRectangle hPullback
    _ = ∫ q in unitPolarRectangle, 2 * q.1 ^ (2 : ℕ) := by
      rw [setIntegral_indicator hUnit, inter_eq_right.mpr hSubset]
    _ = (∫ r in Ioo (0 : ℝ) 1, 2 * r ^ (2 : ℕ)) * (∫ _θ in angles, (1 : ℝ)) := by
      simpa only [unitPolarRectangle, mul_one] using
        setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          (fun r : ℝ => 2 * r ^ (2 : ℕ)) (fun _θ : ℝ => (1 : ℝ)) (Ioo 0 1) angles
    _ = 4 * Real.pi / 3 := by rw [radial_square_integral, hAngleVolume]; ring

private theorem euclidean_disk_radial_integral :
    (∫ p in ball (0 : 𝔼[2]) 1, 2 * ‖p‖) = 4 * Real.pi / 3 := by
  have h := planeCartesian_preserves_volume.setIntegral_preimage_emb planeCartesian.measurableEmbedding
    (fun q => 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) cartesianDisk
  simp_rw [planeCartesian_disk_preimage, planeCartesian_normSq, Real.sqrt_sq (norm_nonneg _)] at h
  exact h.trans cartesianDisk_polar_integral

/-- The actual source-volume integral is evaluated by a volume-preserving
Cartesian split and the independently verified planar polar change of variables.

Math Workspace anchor: h-e53b04c92443dc0f
-/
theorem vectorCylinder_source_integral (H : ℝ) (hH : 0 < H) :
    (∫ p in vectorCylinderDomain H, vectorCylinderJacobian p) = 4 * Real.pi * H / 3 := by
  let e := (euclidean_pivot_prod (Fin.last 2)).toHomeomorph.toMeasurableEquiv
  let sourceProduct : Set (ℝ × 𝔼[2]) := Ioo 0 H ×ˢ ball 0 1
  let weight := fun q : ℝ × 𝔼[2] => (1 : ℝ) * (2 * ‖q.2‖)
  have hPreserving : MeasurePreserving e (volume : Measure 𝔼[3])
      ((volume : Measure ℝ).prod (volume : Measure 𝔼[2])) :=
    measurePreserving_euclidean_pivot_prod (Fin.last 2)
  have hDomain : e ⁻¹' sourceProduct = vectorCylinderDomain H := by
    ext p
    change (p 2 ∈ Ioo 0 H ∧ vectorCylinderBase p ∈ ball 0 1) ↔ _
    rw [mem_ball, dist_zero_right, nonneg_lt_one_iff_sq (norm_nonneg _), vectorCylinderBase_sq]
    exact and_comm
  have hWeight (p : 𝔼[3]) : weight (e p) = vectorCylinderJacobian p := by
    change (1 : ℝ) * (2 * ‖vectorCylinderBase p‖) = _
    rw [one_mul, vectorCylinderJacobian_eq, ← vectorCylinderBase_sq, Real.sqrt_sq (norm_nonneg _)]
  calc
    _ = ∫ p in e ⁻¹' sourceProduct, weight (e p) := by rw [hDomain]; simp_rw [hWeight]
    _ = ∫ q in sourceProduct, weight q ∂(volume : Measure ℝ).prod (volume : Measure 𝔼[2]) :=
      hPreserving.setIntegral_preimage_emb e.measurableEmbedding weight sourceProduct
    _ = (∫ _s in Ioo (0 : ℝ) H, (1 : ℝ)) * ∫ p in ball (0 : 𝔼[2]) 1, 2 * ‖p‖ :=
      setIntegral_prod_mul (fun _ => 1) (fun p : 𝔼[2] => 2 * ‖p‖) (Ioo 0 H) (ball 0 1)
    _ = 4 * Real.pi * H / 3 := by
      rw [integral_one_Ioo hH.le, sub_zero, euclidean_disk_radial_integral]
      ring

/-- Ordinary finite fiber length associated with the actual normalized Hausdorff measure. -/
def vectorCylinderFiberLength (H : ℝ) (y : 𝔼[2]) : ℝ :=
  (normalizedHausdorffMeasure 1 (vectorCylinderFiber H y)).toReal

private def outputRectangle (H : ℝ) : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 H

private def outputWeight (q : ℝ × ℝ) : ℝ := 2 * Real.pi * Real.sqrt q.1

private theorem vectorCylinderFiberLength_pullback (H : ℝ) (y : 𝔼[2]) :
    vectorCylinderFiberLength H y =
      (outputRectangle H).indicator outputWeight (planeCartesian y) := by
  rw [vectorCylinderFiberLength, vectorCylinder_fiber_measure]
  by_cases h : y 0 ∈ Ioo 0 1 ∧ y 1 ∈ Ioo 0 H
  · rw [if_pos h, ENNReal.toReal_ofReal (by positivity), indicator_of_mem (show
        planeCartesian y ∈ outputRectangle H from h)]
    rfl
  · rw [if_neg h, ENNReal.toReal_zero, indicator_of_notMem (show
        planeCartesian y ∉ outputRectangle H from h)]

private theorem integral_sqrt_unit :
    (∫ t in Ioo (0 : ℝ) 1, Real.sqrt t) = 2 / 3 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
  norm_num [Real.zero_rpow]

/-- The target-plane integral is evaluated separately using the full physical
fiber law and Cartesian product Lebesgue measure.

Math Workspace anchor: h-e53b04c92443dc0f
-/
theorem vectorCylinder_target_integral (H : ℝ) (hH : 0 < H) :
    (∫ y : 𝔼[2], vectorCylinderFiberLength H y) = 4 * Real.pi * H / 3 := by
  have hRectangle : MeasurableSet (outputRectangle H) := measurableSet_Ioo.prod measurableSet_Ioo
  calc
    _ = ∫ y : 𝔼[2], (outputRectangle H).indicator outputWeight (planeCartesian y) := by
      simp_rw [vectorCylinderFiberLength_pullback]
    _ = ∫ q : ℝ × ℝ, (outputRectangle H).indicator outputWeight q :=
      planeCartesian_preserves_volume.integral_comp' _
    _ = ∫ q in outputRectangle H, outputWeight q := integral_indicator hRectangle
    _ = (∫ t in Ioo (0 : ℝ) 1, 2 * Real.pi * Real.sqrt t) * ∫ _s in Ioo (0 : ℝ) H, (1 : ℝ) := by
      simpa only [outputRectangle, outputWeight, mul_one] using
        setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          (fun t : ℝ => 2 * Real.pi * Real.sqrt t) (fun _s : ℝ => (1 : ℝ)) (Ioo 0 1) (Ioo 0 H)
    _ = 4 * Real.pi * H / 3 := by
      rw [integral_const_mul, integral_sqrt_unit, integral_one_Ioo hH.le, sub_zero]
      ring

private theorem vectorCylinder_source_integrable (H : ℝ) (hH : 0 < H) :
    IntegrableOn vectorCylinderJacobian (vectorCylinderDomain H) volume := by
  have hCoord (i : Fin 3) : Continuous fun p : 𝔼[3] => p i :=
    (show 𝔼[3] →L[ℝ] ℝ from PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).continuous
  have hContinuous : Continuous vectorCylinderJacobian := by
    rw [show vectorCylinderJacobian = (fun p : 𝔼[3] => 2 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2))
      from funext vectorCylinderJacobian_eq]
    exact continuous_const.mul (Real.continuous_sqrt.comp ((hCoord 0).pow 2 |>.add ((hCoord 1).pow 2)))
  have hBound : vectorCylinderDomain H ⊆ closedBall (0 : 𝔼[3]) (Real.sqrt (1 + H ^ 2)) := by
    intro p hp
    change (p 0 ^ 2 + p 1 ^ 2 < 1 ∧ p 2 ∈ Ioo 0 H) at hp
    have hHeight : p 2 ^ 2 ≤ H ^ 2 := (sq_le_sq₀ hp.2.1.le hH.le).2 hp.2.2.le
    rw [mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg p)]
    apply Real.sqrt_le_sqrt
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    linarith [hp.1]
  exact (hContinuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hBound

private theorem outputWeight_continuous : Continuous outputWeight :=
  continuous_const.mul (Real.continuous_sqrt.comp continuous_fst)

private theorem vectorCylinder_fiber_ofReal (H : ℝ) (y : 𝔼[2]) :
    ENNReal.ofReal (vectorCylinderFiberLength H y) =
      normalizedHausdorffMeasure 1 (vectorCylinderFiber H y) := by
  apply ENNReal.ofReal_toReal
  rw [vectorCylinder_fiber_measure]
  split_ifs <;> simp

/-- The exact all-height fiber law is Borel measurable. -/
theorem vectorCylinder_fiber_measure_measurable (H : ℝ) :
    Measurable (fun y : 𝔼[2] => normalizedHausdorffMeasure 1 (vectorCylinderFiber H y)) := by
  have hRectangle : MeasurableSet (outputRectangle H) := measurableSet_Ioo.prod measurableSet_Ioo
  have hm : Measurable (vectorCylinderFiberLength H) := by
    simpa only [Function.comp_def, ← vectorCylinderFiberLength_pullback] using
      (outputWeight_continuous.measurable.indicator hRectangle).comp planeCartesian.measurable
  simpa only [Function.comp_def, vectorCylinder_fiber_ofReal] using ENNReal.measurable_ofReal.comp hm

private theorem vectorCylinder_target_integrable (H : ℝ) :
    Integrable (vectorCylinderFiberLength H) volume := by
  have hRectangle : MeasurableSet (outputRectangle H) := measurableSet_Ioo.prod measurableSet_Ioo
  have hCompact : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) H) := isCompact_Icc.prod isCompact_Icc
  have hIntegrableOn : IntegrableOn outputWeight (outputRectangle H) volume :=
    (outputWeight_continuous.continuousOn.integrableOn_compact hCompact).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hIntegrable := hIntegrableOn.integrable_indicator hRectangle
  have hTransport := planeCartesian_preserves_volume.integrable_comp_of_integrable hIntegrable
  simpa only [Function.comp_def, ← vectorCylinderFiberLength_pullback] using hTransport

/-- The two independently evaluated nonnegative Lebesgue integrals on the
original domain and full output plane have the value in the exercise.

Math Workspace anchor: h-774e66e75ef6ddb6
-/
theorem vectorCylinder_coarea_values (H : ℝ) (hH : 0 < H) :
    (∫⁻ p in vectorCylinderDomain H, ENNReal.ofReal (vectorCylinderJacobian p)) =
        ENNReal.ofReal (4 * Real.pi * H / 3) ∧
      (∫⁻ y : 𝔼[2], normalizedHausdorffMeasure 1 (vectorCylinderFiber H y)) =
        ENNReal.ofReal (4 * Real.pi * H / 3) := by
  constructor
  · rw [← ofReal_integral_eq_lintegral_ofReal (vectorCylinder_source_integrable H hH)
        (ae_of_all _ fun p => by rw [vectorCylinderJacobian_eq]; positivity),
      vectorCylinder_source_integral H hH]
  · calc
      _ = ∫⁻ y : 𝔼[2], ENNReal.ofReal (vectorCylinderFiberLength H y) := by
        simp only [vectorCylinder_fiber_ofReal]
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (vectorCylinder_target_integrable H)
              (ae_of_all _ fun _ => ENNReal.toReal_nonneg),
          vectorCylinder_target_integral H hH]

end

end MathLibrary.GeometricMeasureTheory
