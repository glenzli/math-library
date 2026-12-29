import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.Isometry

open MeasureTheory MeasureTheory.Measure Set WithLp
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

private abbrev EuclideanCoordinates (m : ℕ) := EuclideanSpace ℝ (Fin m)

private def coordinateUnitBox (m : ℕ) : Set (Fin m → ℝ) :=
  Icc 0 1

/-- The closed unit cube with the Euclidean metric.

Math Workspace anchor: h-72a9eb7ab78bd163
-/
def euclideanUnitCube (m : ℕ) : Set (EuclideanCoordinates m) :=
  ofLp ⁻¹' coordinateUnitBox m

/-- The normalizing constant is the unweighted Hausdorff measure of the
Euclidean unit cube at its intrinsic dimension.

Math Workspace anchor: h-72a9eb7ab78bd163
-/
noncomputable def hausdorffCubeConstant (m : ℕ) : ℝ≥0∞ :=
  (Measure.hausdorffMeasure (m : ℝ) : Measure (EuclideanCoordinates m)) (euclideanUnitCube m)

/-- In every ambient space use the same constant from the `m`-dimensional Euclidean cube.

Math Workspace anchor: h-72a9eb7ab78bd163
-/
noncomputable def normalizedHausdorffMeasure {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (m : ℕ) : Measure X :=
  (hausdorffCubeConstant m)⁻¹ • Measure.hausdorffMeasure (m : ℝ)

private theorem coordinateUnitBox_volume (m : ℕ) :
    (volume : Measure (Fin m → ℝ)) (coordinateUnitBox m) = 1 := by
  rw [coordinateUnitBox, Real.volume_Icc_pi]
  simp

private theorem coordinateUnitBox_hausdorffMeasure (m : ℕ) :
    (Measure.hausdorffMeasure (m : ℝ) : Measure (Fin m → ℝ)) (coordinateUnitBox m) = 1 := by
  have h : (Measure.hausdorffMeasure (m : ℝ) : Measure (Fin m → ℝ)) = volume := by
    simpa only [Fintype.card_fin] using (hausdorffMeasure_pi_real (ι := Fin m))
  rw [h, coordinateUnitBox_volume]

/-- Lebesgue volume of the closed Euclidean unit cube.

Math Workspace anchor: h-72a9eb7ab78bd163
-/
theorem euclideanUnitCube_volume (m : ℕ) :
    (volume : Measure (EuclideanCoordinates m)) (euclideanUnitCube m) = 1 := by
  rw [euclideanUnitCube, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    (show MeasurableSet (coordinateUnitBox m) from measurableSet_Icc).nullMeasurableSet,
    coordinateUnitBox_volume]

private theorem ofLp_image_euclideanUnitCube (m : ℕ) :
    (ofLp : EuclideanCoordinates m → (Fin m → ℝ)) '' euclideanUnitCube m = coordinateUnitBox m := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨toLp 2 x, ?_, by simp⟩
    simpa [euclideanUnitCube] using hx

private theorem toLp_image_coordinateUnitBox (m : ℕ) :
    (toLp 2 : (Fin m → ℝ) → EuclideanCoordinates m) '' coordinateUnitBox m = euclideanUnitCube m := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [euclideanUnitCube] using hy
  · intro hx
    exact ⟨ofLp x, hx, by simp⟩

/-- The cube has the two quantitative bounds given in the textbook.

Math Workspace anchor: h-72a9eb7ab78bd163
-/
theorem hausdorffCubeConstant_bounds (m : ℕ) :
    1 ≤ hausdorffCubeConstant m ∧ hausdorffCubeConstant m ≤ (m : ℝ≥0∞) ^ ((m : ℝ) / 2) := by
  constructor
  · have h := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin m => ℝ)).hausdorffMeasure_image_le
      (d := (m : ℝ)) (by positivity) (euclideanUnitCube m)
    simpa only [ofLp_image_euclideanUnitCube, coordinateUnitBox_hausdorffMeasure,
      ENNReal.coe_one, ENNReal.one_rpow, one_mul, hausdorffCubeConstant] using h
  · have h := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin m => ℝ)).hausdorffMeasure_image_le
      (d := (m : ℝ)) (by positivity) (coordinateUnitBox m)
    rw [toLp_image_coordinateUnitBox, coordinateUnitBox_hausdorffMeasure, mul_one, Fintype.card_fin] at h
    have hhalf : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hhalf, ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (m : ℝ) = (m : ℝ) / 2 by ring] at h
    exact h

/-- The normalization uses a strictly positive finite constant.

Math Workspace anchor: h-72a9eb7ab78bd163
-/
theorem hausdorffCubeConstant_pos_lt_top (m : ℕ) :
    0 < hausdorffCubeConstant m ∧ hausdorffCubeConstant m < ∞ := by
  have h := hausdorffCubeConstant_bounds m
  exact ⟨zero_lt_one.trans_le h.1,
    h.2.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top m))⟩

private theorem hausdorffMeasure_euclidean_eq_cube_smul (m : ℕ) :
    (Measure.hausdorffMeasure (m : ℝ) : Measure (EuclideanCoordinates m)) =
      hausdorffCubeConstant m • volume := by
  let μ : Measure (EuclideanCoordinates m) := Measure.hausdorffMeasure (m : ℝ)
  haveI : IsAddHaarMeasure μ := by
    simpa only [μ, finrank_euclideanSpace_fin] using
      (isAddHaarMeasure_hausdorffMeasure (E := EuclideanCoordinates m))
  let c := addHaarScalarFactor μ volume
  have hc : μ = c • volume := isAddLeftInvariant_eq_smul μ volume
  have hc_eq : hausdorffCubeConstant m = (c : ℝ≥0∞) := by
    change μ (euclideanUnitCube m) = _
    rw [hc, Measure.coe_nnreal_smul_apply, euclideanUnitCube_volume, mul_one]
  ext1 s hs
  change μ s = _
  rw [hc, hc_eq, Measure.coe_nnreal_smul_apply, Measure.smul_apply, smul_eq_mul]

/-- On the true Euclidean space the normalized measure equals Lebesgue measure as
a Borel measure.

Math Workspace anchor: h-72a9eb7ab78bd163
-/
theorem normalizedHausdorffMeasure_eq_volume (m : ℕ) :
    (normalizedHausdorffMeasure m : Measure (EuclideanCoordinates m)) = volume := by
  have hc := hausdorffCubeConstant_pos_lt_top m
  rw [normalizedHausdorffMeasure, hausdorffMeasure_euclidean_eq_cube_smul, smul_smul,
    ENNReal.inv_mul_cancel hc.1.ne' hc.2.ne, one_smul]

/-- The boundary of the Euclidean unit cube has zero unweighted Hausdorff measure.

Math Workspace anchor: h-72a9eb7ab78bd163
-/
theorem euclideanUnitCube_frontier_hausdorffMeasure_zero (m : ℕ) :
    (Measure.hausdorffMeasure (m : ℝ) : Measure (EuclideanCoordinates m))
      (frontier (euclideanUnitCube m)) = 0 := by
  have hconv : Convex ℝ (euclideanUnitCube m) :=
    (convex_Icc (0 : Fin m → ℝ) 1).linear_preimage
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap
  rw [hausdorffMeasure_euclidean_eq_cube_smul, Measure.smul_apply, smul_eq_mul,
    hconv.addHaar_frontier volume, mul_zero]

/-- Every coordinate half-open Euclidean cube has normalized measure equal to
its side length raised to its dimension.

Math Workspace anchor: h-72a9eb7ab78bd163
-/
theorem normalizedHausdorffMeasure_halfOpenCube (m : ℕ) (a : Fin m → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (normalizedHausdorffMeasure m : Measure (EuclideanCoordinates m))
      (ofLp ⁻¹' pi univ (fun i => Ico (a i) (a i + r))) = ENNReal.ofReal (r ^ m) := by
  have hbox : MeasurableSet (pi univ (fun i => Ico (a i) (a i + r))) :=
    MeasurableSet.pi (countable_univ) (fun _ _ => measurableSet_Ico)
  rw [normalizedHausdorffMeasure_eq_volume,
    (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage hbox.nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ico, ENNReal.ofReal_pow hr]

/-- An isometric chart computes normalized Hausdorff measure of an image from
the genuine Lebesgue measure on the intrinsic coordinate domain.

Math Workspace anchor: h-72a9eb7ab78bd163
-/
theorem normalizedHausdorffMeasure_isometry_image {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ} {f : EuclideanCoordinates m → X}
    (hf : Isometry f) (s : Set (EuclideanCoordinates m)) :
    normalizedHausdorffMeasure m (f '' s) = volume s := by
  rw [← normalizedHausdorffMeasure_eq_volume m]
  simp only [normalizedHausdorffMeasure, Measure.smul_apply,
    hf.hausdorffMeasure_image (Or.inl (by positivity : 0 ≤ (m : ℝ)))]

/-- As ambient measures, Euclidean chart volume equals normalized Hausdorff
measure restricted to the isometric image.

Math Workspace anchor: h-72a9eb7ab78bd163
-/
theorem normalizedHausdorffMeasure_map_isometry {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ} {f : EuclideanCoordinates m → X} (hf : Isometry f) :
    Measure.map f volume = (normalizedHausdorffMeasure m).restrict (range f) := by
  rw [← normalizedHausdorffMeasure_eq_volume m]
  simp only [normalizedHausdorffMeasure, Measure.map_smul,
    hf.map_hausdorffMeasure (Or.inl (by positivity : 0 ≤ (m : ℝ))), Measure.restrict_smul]

section AffinePlanes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The measure on every affine plane is independent of the chosen orthogonal
coordinates, with that plane's intrinsic dimension as exponent.

Math Workspace anchor: h-72a9eb7ab78bd163
-/
theorem normalizedHausdorffMeasure_affinePlane_map {m : ℕ} (P : AffineSubspace ℝ E)
    (e : EuclideanCoordinates m ≃ᵢ P) :
    Measure.map (fun x => (e x : E)) volume =
      (normalizedHausdorffMeasure m).restrict (P : Set E) := by
  have hi : Isometry (fun x => (e x : E)) := isometry_subtype_coe.comp e.isometry
  have hr : range (fun x => (e x : E)) = (P : Set E) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e y).property
    · intro hx
      obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  rw [normalizedHausdorffMeasure_map_isometry hi, hr]

/-- Every finite-dimensional nonempty affine plane has orthogonal affine
coordinates exhibiting the normalized Hausdorff measure as its intrinsic volume.

Math Workspace anchor: h-72a9eb7ab78bd163
-/
theorem normalizedHausdorffMeasure_affinePlane {m : ℕ} [FiniteDimensional ℝ E]
    (P : AffineSubspace ℝ E) [Nonempty P] (hm : Module.finrank ℝ P.direction = m) :
    ∃ e : EuclideanCoordinates m ≃ᵃⁱ[ℝ] P,
      Measure.map (fun x => (e x : E)) volume =
        (normalizedHausdorffMeasure m).restrict (P : Set E) := by
  subst m
  let p : P := Classical.choice inferInstance
  let linearChart := (stdOrthonormalBasis ℝ P.direction).repr.symm
  let chart := linearChart.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ p)
  exact ⟨chart, normalizedHausdorffMeasure_affinePlane_map P chart.toIsometryEquiv⟩

end AffinePlanes

end MathLibrary.GeometricMeasureTheory
