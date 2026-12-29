import MathLibrary.GeometricMeasureTheory.SquaredRadiusBallLaw.SquaredRadiusBallPushforward
import Mathlib.MeasureTheory.Constructions.HaarToSphere

open Function MeasureTheory Metric Set
open scoped ENNReal Gradient Pointwise

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => (sphere (0 : 𝔼[m+1]) 1)

/-- The normalized codimension-one Hausdorff measure on the actual unit sphere. -/
noncomputable def radialSphereArea (m : ℕ) : Measure 𝕊[m] :=
  (normalizedHausdorffMeasure m : Measure 𝔼[m+1]).comap Subtype.val

theorem radialSphereArea_apply (m : ℕ) (B : Set 𝕊[m]) :
    radialSphereArea m B = normalizedHausdorffMeasure m (Subtype.val '' B) :=
  comap_subtype_coe_apply isClosed_sphere.measurableSet _ _

/-- The genuine punctured unit cone of a directional subset of the sphere. -/
def radialUnitSector {m : ℕ} (B : Set 𝕊[m]) : Set 𝔼[m+1] :=
  Ioo (0 : ℝ) 1 • (Subtype.val '' B)

private theorem norm_smul_radialUnitSphere {m : ℕ} (θ : 𝕊[m]) {r : ℝ}
    (hr : 0 ≤ r) : ‖r • (θ : 𝔼[m+1])‖ = r := by
  rw [norm_smul, mem_sphere_zero_iff_norm.mp θ.prop, Real.norm_of_nonneg hr, mul_one]

theorem measurableSet_radialUnitSector {m : ℕ} {B : Set 𝕊[m]} (hB : MeasurableSet B) :
    MeasurableSet (radialUnitSector B) := by
  let f : ↥𝕊[m] × Ioi (0 : ℝ) → 𝔼[m+1] := Subtype.val ∘ (homeomorphUnitSphereProd 𝔼[m+1]).symm
  let one : Ioi (0 : ℝ) := ⟨1, by norm_num⟩
  have hF : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).comp
      (homeomorphUnitSphereProd 𝔼[m+1]).symm.measurableEmbedding
  have hImage : f '' (B ×ˢ Iio one) = radialUnitSector B := by
    ext x
    constructor
    · rintro ⟨⟨θ, s⟩, ⟨hθ, hs⟩, rfl⟩
      exact ⟨s.val, ⟨s.prop, hs⟩, θ.val, mem_image_of_mem _ hθ, rfl⟩
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, rfl⟩
      exact ⟨⟨θ, ⟨r, hr.1⟩⟩, ⟨hθ, hr.2⟩, rfl⟩
  rw [← hImage]
  exact hF.measurableSet_image.mpr (hB.prod measurableSet_Iio)

private theorem radialUnitSector_subset_regular {m : ℕ} (B : Set 𝕊[m]) :
    radialUnitSector B ⊆ scalarRegularPoints (@euclideanSquaredRadius (m+1)) (ball 0 1) := by
  rw [euclideanSquaredRadius_regular_ball]
  rintro _ ⟨r, hr, _, ⟨θ, _, rfl⟩, rfl⟩
  have hNorm := norm_smul_radialUnitSphere θ hr.1.le
  refine ⟨by simpa only [mem_ball, dist_zero_right, hNorm] using hr.2, ?_⟩
  intro hx
  have hx0 : r • (θ : 𝔼[m+1]) = 0 := mem_singleton_iff.mp hx
  exact hr.1.ne' (by simpa only [hx0, norm_zero] using hNorm.symm)

private theorem sphere_inter_radialUnitSector {m : ℕ} (B : Set 𝕊[m]) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    sphere (0 : 𝔼[m+1]) r ∩ radialUnitSector B = r • (Subtype.val '' B) := by
  ext x
  constructor
  · rintro ⟨hx, ⟨s, hs, _, ⟨θ, hθ, rfl⟩, rfl⟩⟩
    have hEq := (norm_smul_radialUnitSphere θ hs.1.le).symm.trans (mem_sphere_zero_iff_norm.mp hx)
    exact ⟨θ.val, mem_image_of_mem _ hθ, by rw [hEq]⟩
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    exact ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_radialUnitSphere θ hr.1.le),
      ⟨r, hr, θ.val, mem_image_of_mem _ hθ, rfl⟩⟩

private theorem radialSphereArea_scale {m : ℕ} (B : Set 𝕊[m]) {r : ℝ} (hr : 0 < r) :
    normalizedHausdorffMeasure m (r • (Subtype.val '' B)) =
      (ENNReal.ofReal r) ^ m * radialSphereArea m B := by
  rw [radialSphereArea_apply]
  simp only [normalizedHausdorffMeasure, Measure.smul_apply,
    Measure.hausdorffMeasure_smul₀ (show (0 : ℝ) ≤ (m : ℝ) by positivity) hr.ne', NNReal.rpow_natCast]
  have hn : (↑‖r‖₊ : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
    congr 1
    exact NNReal.eq (Real.norm_of_nonneg hr.le)
  change (hausdorffCubeConstant m)⁻¹ *
      ((↑(‖r‖₊ ^ m) : ℝ≥0∞) * Measure.hausdorffMeasure (m : ℝ) (Subtype.val '' B)) =
    (ENNReal.ofReal r) ^ m * ((hausdorffCubeConstant m)⁻¹ * Measure.hausdorffMeasure (m : ℝ) (Subtype.val '' B))
  rw [ENNReal.coe_pow, hn]
  ac_rfl

private theorem radialSphereArea_shape_factor (m : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 ^ 2)) :
    (1 / ENNReal.ofReal (2 * Real.sqrt t)) * (ENNReal.ofReal (Real.sqrt t)) ^ m =
      squaredRadiusDensityShape (m+1) 1 t := by
  have hS := Real.sqrt_pos.2 ht.1
  have hInv : 1 / ENNReal.ofReal (2 * Real.sqrt t) = ENNReal.ofReal (1 / (2 * Real.sqrt t)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one]
  rw [hInv, ← ENNReal.ofReal_pow hS.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * Real.sqrt t)),
    squaredRadiusDensityShape, indicator_of_mem ht]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.1.le,
    show ((m+1 : ℕ) : ℝ) / 2 - 1 = (1/2 : ℝ) * m - 1/2 by push_cast; ring,
    Real.rpow_sub ht.1]
  field_simp

private theorem radialUnitSector_density {m : ℕ} {B : Set 𝕊[m]} (hB : MeasurableSet B) (t : ℝ) :
    scalarRegularPushforwardDensity (@euclideanSquaredRadius (m+1)) (ball 0 1)
      ((radialUnitSector B).indicator 1) t = radialSphereArea m B * squaredRadiusDensityShape (m+1) 1 t := by
  have hC := measurableSet_radialUnitSector hB
  by_cases ht : t ∈ Ioo (0 : ℝ) (1 ^ 2)
  · have hS := Real.sqrt_pos.2 ht.1
    have hR : Real.sqrt t ∈ Ioo (0 : ℝ) 1 := ⟨hS, (sq_lt_sq₀ hS.le zero_le_one).mp (by
      rw [Real.sq_sqrt ht.1.le]
      exact ht.2)⟩
    rw [scalarRegularPushforwardDensity, euclideanSquaredRadius_regular_fiber one_pos ht]
    let f := sphere (0 : 𝔼[m+1]) (Real.sqrt t)
    let k : ℝ≥0∞ := 1 / ENNReal.ofReal (2 * Real.sqrt t)
    calc
      _ = ∫⁻ x in f, (radialUnitSector B).indicator (fun _ => k) x ∂(normalizedHausdorffMeasure m) := by
        apply setLIntegral_congr_fun isClosed_sphere.measurableSet
        intro x hx
        change (radialUnitSector B).indicator 1 x / ENNReal.ofReal ‖∇ (@euclideanSquaredRadius (m+1)) x‖ =
          (radialUnitSector B).indicator (fun _ => k) x
        rw [euclideanSquaredRadius_gradient_norm, mem_sphere_zero_iff_norm.mp hx]
        by_cases hCen : x ∈ radialUnitSector B
        · simp only [indicator_of_mem hCen, Pi.one_apply, k]
        · simp only [indicator_of_notMem hCen, ENNReal.zero_div]
      _ = ∫⁻ _ in f ∩ radialUnitSector B, k ∂(normalizedHausdorffMeasure m) := by
        rw [lintegral_indicator hC, Measure.restrict_restrict hC, inter_comm]
      _ = _ := by
        rw [setLIntegral_const, sphere_inter_radialUnitSector B hR, radialSphereArea_scale B hS,
          ← mul_assoc, radialSphereArea_shape_factor m ht, mul_comm]
  · rw [scalarRegularPushforwardDensity, euclideanSquaredRadius_regular_fiber_empty one_pos ht,
      squaredRadiusDensityShape, indicator_of_notMem ht, mul_zero, setLIntegral_empty]

theorem volume_radialUnitSector {m : ℕ} {B : Set 𝕊[m]} (hB : MeasurableSet B) :
    (volume : Measure 𝔼[m+1]) (radialUnitSector B) = radialSphereArea m B * (((m+1 : ℕ) : ℝ≥0∞)⁻¹) := by
  have hC := measurableSet_radialUnitSector hB
  have hA : Measurable ((radialUnitSector B).indicator (1 : 𝔼[m+1] → ℝ≥0∞)) := measurable_const.indicator hC
  obtain ⟨hVol, hDens⟩ := scalarRegularPushforward_apply_borel (m := m)
    (u := @euclideanSquaredRadius (m+1)) (U := ball 0 1) isOpen_ball
    (euclideanSquaredRadius_contDiff (m+1)).contDiffOn (hA.comp measurable_subtype_coe) MeasurableSet.univ
  have hMass : (∫⁻ t, squaredRadiusDensityShape (m+1) 1 t) = (((m+1 : ℕ) : ℝ≥0∞)⁻¹) := by
    rw [squaredRadius_densityShape_mass (Nat.succ_pos m) (by norm_num : (0 : ℝ) < 1),
      one_pow, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_natCast, one_div]
  rw [preimage_univ, inter_univ, lintegral_indicator_one hC,
    Measure.restrict_apply hC, inter_eq_left.mpr (radialUnitSector_subset_regular B)] at hVol
  rw [Measure.restrict_univ] at hDens
  rw [← hVol, hDens]
  simp_rw [radialUnitSector_density hB]
  rw [lintegral_const_mul _ (measurable_squaredRadiusDensityShape _ _), hMass]

/-- The angular law in Haar polar coordinates equals normalized Hausdorff measure on every Borel sector. -/
theorem volume_unitSphere_measure_eq_normalized_hausdorff (m : ℕ) :
    (volume : Measure 𝔼[m+1]).toSphere =
      (normalizedHausdorffMeasure m : Measure 𝔼[m+1]).comap (fun θ : 𝕊[m] => (θ : 𝔼[m+1])) := by
  change (volume : Measure 𝔼[m+1]).toSphere = radialSphereArea m
  ext B hB
  rw [Measure.toSphere_apply' _ hB, finrank_euclideanSpace, Fintype.card_fin]
  change (((m+1 : ℕ) : ℝ≥0∞) * (volume : Measure 𝔼[m+1]) (radialUnitSector B)) = radialSphereArea m B
  rw [volume_radialUnitSector hB]
  calc
    _ = (((m+1 : ℕ) : ℝ≥0∞) * (((m+1 : ℕ) : ℝ≥0∞)⁻¹)) * radialSphereArea m B := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]

instance radialSphereArea_isFiniteMeasure (m : ℕ) : IsFiniteMeasure (radialSphereArea m) := by
  change IsFiniteMeasure ((normalizedHausdorffMeasure m : Measure 𝔼[m+1]).comap Subtype.val : Measure 𝕊[m])
  rw [← volume_unitSphere_measure_eq_normalized_hausdorff]
  infer_instance

end MathLibrary.GeometricMeasureTheory
