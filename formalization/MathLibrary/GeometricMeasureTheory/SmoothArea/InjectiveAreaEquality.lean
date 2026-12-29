import MathLibrary.GeometricMeasureTheory.HausdorffNormalization.NormalizedHausdorffMeasure
import MathLibrary.Analysis.Area.LinearHausdorffArea
import MathLibrary.Analysis.Area.NearLinearBorelPartition
import MathLibrary.Analysis.Area.RelativeLinearImageMeasure
import Mathlib.Topology.Instances.Matrix

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The measurable extended nonnegative Gram Jacobian of the actual derivative.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
noncomputable def rectifiableAreaDensity {m n : ℕ} (F : 𝔼[m] → 𝔼[n]) (x : 𝔼[m]) : ℝ≥0∞ :=
  ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ F x))

/-- The Gram Jacobian is continuous in the rectangular derivative matrix.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
theorem continuous_areaGramJacobian (m n : ℕ) :
    Continuous (rectangular_gram_jacobian : (𝔼[m] →L[ℝ] 𝔼[n]) → ℝ) := by
  let matrix (A : 𝔼[m] →L[ℝ] 𝔼[n]) :=
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.toLinearMap
  have hm : Continuous matrix := by
    apply continuous_matrix
    intro i j
    have hv : Continuous (fun A : 𝔼[m] →L[ℝ] 𝔼[n] => A (EuclideanSpace.basisFun (Fin m) ℝ j)) :=
      continuous_id.clm_apply continuous_const
    simpa only [matrix, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr,
      ContinuousLinearMap.coe_coe] using (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp hv
  change Continuous (fun A => Real.sqrt ((matrix A).transpose * matrix A).det)
  exact Real.continuous_sqrt.comp (hm.matrix_transpose.matrix_mul hm).matrix_det

/-- The Gram Jacobian of the derivative is Borel measurable.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
theorem measurable_rectifiableAreaDensity {m n : ℕ} (F : 𝔼[m] → 𝔼[n]) :
    Measurable (rectifiableAreaDensity F) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_areaGramJacobian m n).measurable.comp (measurable_fderiv ℝ F))

private noncomputable def lowerAreaFactor (m : ℕ) (ε : ℝ≥0) : ℝ≥0∞ :=
  (↑(1 - ε : ℝ≥0) : ℝ≥0∞) ^ m

private noncomputable def upperAreaFactor (m : ℕ) (ε : ℝ≥0) : ℝ≥0∞ :=
  (↑(1 + ε : ℝ≥0) : ℝ≥0∞) ^ m

/-- Relative perturbation of a rectangular linear map bounds its actual Gram
Jacobian by the same two distortion factors as its image volume.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
theorem rectangularGramJacobian_bounds_of_relative_error {m n : ℕ}
    {A B : 𝔼[m] →L[ℝ] 𝔼[n]} {ε : ℝ≥0}
    (hA : Injective A) (hε : ε < 1)
    (herror : ∀ v, ‖(B - A) v‖ ≤ (ε : ℝ) * ‖A v‖) :
    lowerAreaFactor m ε * ENNReal.ofReal (rectangular_gram_jacobian A) ≤
      ENNReal.ofReal (rectangular_gram_jacobian B) ∧
    ENNReal.ofReal (rectangular_gram_jacobian B) ≤
      upperAreaFactor m ε * ENNReal.ofReal (rectangular_gram_jacobian A) := by
  have hchord (x y : 𝔼[m]) :
      ‖B y - B x - A (y - x)‖ ≤ (ε : ℝ) * ‖A (y - x)‖ := by
    simpa only [ContinuousLinearMap.sub_apply, B.map_sub] using herror (y - x)
  have h := euclideanHausdorffMeasure_image_bounds_of_relative_linear_chord_bound
    (f := B) (s := euclideanUnitCube m) hA hε
    (fun x _ y _ => hchord x y) m
  simpa only [euclidean_hausdorff_measure_image_linear_map, euclideanUnitCube_volume, mul_one,
    lowerAreaFactor, upperAreaFactor] using h

private theorem mul_le_mul_of_common_area_bounds {a b p x y : ℝ≥0∞}
    (hx : x ≤ b * p) (hy : a * p ≤ y) : a * x ≤ b * y := by
  calc
    a * x ≤ a * (b * p) := by gcongr
    _ = b * (a * p) := by ac_rfl
    _ ≤ b * y := by gcongr

private theorem image_and_integral_bounds_on_piece {m n : ℕ} {F : 𝔼[m] → 𝔼[n]}
    {S : Set 𝔼[m]} {A : 𝔼[m] →L[ℝ] 𝔼[n]} {ε : ℝ≥0}
    (hS : MeasurableSet S) (hA : Injective A) (hε : ε < 1)
    (hchord : ∀ x ∈ S, ∀ y ∈ S, ‖F y - F x - A (y - x)‖ ≤ (ε : ℝ) * ‖A (y - x)‖)
    (hderiv : ∀ x ∈ S, ∀ v, ‖(fderiv ℝ F x - A) v‖ ≤ (ε : ℝ) * ‖A v‖) :
    (lowerAreaFactor m ε * μHE[m] (F '' S) ≤
      upperAreaFactor m ε * (∫⁻ x in S, rectifiableAreaDensity F x)) ∧
    (lowerAreaFactor m ε * (∫⁻ x in S, rectifiableAreaDensity F x) ≤
      upperAreaFactor m ε * μHE[m] (F '' S)) := by
  let p := ENNReal.ofReal (rectangular_gram_jacobian A) * volume S
  have hImage := euclideanHausdorffMeasure_image_bounds_of_relative_linear_chord_bound hA hε hchord m
  rw [euclidean_hausdorff_measure_image_linear_map] at hImage
  change lowerAreaFactor m ε * p ≤ μHE[m] (F '' S) ∧
    μHE[m] (F '' S) ≤ upperAreaFactor m ε * p at hImage
  have hIntegral : lowerAreaFactor m ε * p ≤ (∫⁻ x in S, rectifiableAreaDensity F x) ∧
      (∫⁻ x in S, rectifiableAreaDensity F x) ≤ upperAreaFactor m ε * p := by
    constructor
    · calc
        _ = ∫⁻ _ in S, lowerAreaFactor m ε * ENNReal.ofReal (rectangular_gram_jacobian A) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
          simp only [p, mul_assoc]
        _ ≤ _ := setLIntegral_mono' hS (fun _ hx =>
          (rectangularGramJacobian_bounds_of_relative_error hA hε (hderiv _ hx)).1)
    · calc
        _ ≤ ∫⁻ _ in S, upperAreaFactor m ε * ENNReal.ofReal (rectangular_gram_jacobian A) :=
          setLIntegral_mono' hS (fun _ hx =>
            (rectangularGramJacobian_bounds_of_relative_error hA hε (hderiv _ hx)).2)
        _ = _ := by
          rw [lintegral_const, Measure.restrict_apply_univ]
          simp only [p, mul_assoc]
  exact ⟨mul_le_mul_of_common_area_bounds hImage.2 hIntegral.1,
    mul_le_mul_of_common_area_bounds hIntegral.2 hImage.1⟩

private theorem area_global_comparison {m n : ℕ} {F : 𝔼[m] → 𝔼[n]} {S : Set 𝔼[m]}
    (hS : MeasurableSet S) (hDiff : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (hRank : ∀ x ∈ S, Injective (fderiv ℝ F x)) (hInj : InjOn F S) {ε : ℝ≥0}
    (hε : 0 < ε) (hεOne : ε < 1) :
    (lowerAreaFactor m ε * μHE[m] (F '' S) ≤
      upperAreaFactor m ε * (∫⁻ x in S, rectifiableAreaDensity F x)) ∧
    (lowerAreaFactor m ε * (∫⁻ x in S, rectifiableAreaDensity F x) ≤
      upperAreaFactor m ε * μHE[m] (F '' S)) := by
  obtain ⟨P, A, hMeas, hDisj, hCover, hApprox⟩ :=
    exists_near_linear_borel_partition (f := F) hS hε hεOne
  have hCover' : (⋃ i, P i) = S := by
    rw [hCover]
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hDiff x hx, hRank x hx⟩⟩
  have hSub (i : ℕ) : P i ⊆ S := (subset_iUnion P i).trans hCover'.subset
  have hFCont : ContinuousOn F S := (fun x hx => (hDiff x hx).continuousAt.continuousWithinAt)
  have hMeasImage (i : ℕ) : MeasurableSet (F '' P i) :=
    (hMeas i).image_of_continuousOn_injOn (hFCont.mono (hSub i)) (hInj.mono (hSub i))
  have hDisjImage : Pairwise (Disjoint on (fun i => F '' P i)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hxy := hInj (hSub j hy) (hSub i hx) heq
    exact (Set.disjoint_left.mp (hDisj hij)) hx (hxy ▸ hy)
  have hImageUnion : F '' S = ⋃ i, F '' P i := by rw [← hCover', image_iUnion]
  have hPiece (i : ℕ) :
      (lowerAreaFactor m ε * μHE[m] (F '' P i) ≤
        upperAreaFactor m ε * (∫⁻ x in P i, rectifiableAreaDensity F x)) ∧
      (lowerAreaFactor m ε * (∫⁻ x in P i, rectifiableAreaDensity F x) ≤
        upperAreaFactor m ε * μHE[m] (F '' P i)) := by
    by_cases hp : (P i).Nonempty
    · obtain ⟨hA, hchord, hderiv⟩ := hApprox i hp
      exact image_and_integral_bounds_on_piece (hMeas i) hA hεOne hchord hderiv
    · rw [not_nonempty_iff_eq_empty] at hp
      simp [hp]
  have hMeasure : μHE[m] (F '' S) = ∑' i, μHE[m] (F '' P i) := by
    rw [hImageUnion, measure_iUnion hDisjImage hMeasImage]
  have hIntegral :
      (∫⁻ x in S, rectifiableAreaDensity F x) = ∑' i, ∫⁻ x in P i, rectifiableAreaDensity F x := by
    rw [← hCover', lintegral_iUnion hMeas hDisj]
  rw [hMeasure, hIntegral]
  simp_rw [← ENNReal.tsum_mul_left]
  exact ⟨ENNReal.tsum_le_tsum (fun i => (hPiece i).1),
    ENNReal.tsum_le_tsum (fun i => (hPiece i).2)⟩

/-- The unweighted injective area formula for a Borel set of points where the
actual derivative exists and has full column rank.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
theorem euclideanHausdorffMeasure_image_eq_lintegral_rectifiableAreaDensity {m n : ℕ}
    {F : 𝔼[m] → 𝔼[n]} {S : Set 𝔼[m]} (hS : MeasurableSet S)
    (hDiff : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (hRank : ∀ x ∈ S, Injective (fderiv ℝ F x)) (hInj : InjOn F S) :
    MeasurableSet (F '' S) ∧
      μHE[m] (F '' S) = ∫⁻ x in S, rectifiableAreaDensity F x := by
  have hFCont : ContinuousOn F S := (fun x hx => (hDiff x hx).continuousAt.continuousWithinAt)
  refine ⟨hS.image_of_continuousOn_injOn hFCont hInj, ?_⟩
  let a := μHE[m] (F '' S)
  let b := ∫⁻ x in S, rectifiableAreaDensity F x
  have hlo : Tendsto (lowerAreaFactor m) (𝓝[>] (0 : ℝ≥0)) (𝓝 1) := by
    have hcont : Continuous (lowerAreaFactor m) := by
      change Continuous (fun ε : ℝ≥0 => (↑(1 - ε : ℝ≥0) : ℝ≥0∞) ^ m)
      simp only [← ENNReal.coe_pow]
      exact ENNReal.continuous_coe.comp ((continuous_const.sub continuous_id).pow m)
    simpa [lowerAreaFactor] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hhi : Tendsto (upperAreaFactor m) (𝓝[>] (0 : ℝ≥0)) (𝓝 1) := by
    have hcont : Continuous (upperAreaFactor m) := by
      change Continuous (fun ε : ℝ≥0 => (↑(1 + ε : ℝ≥0) : ℝ≥0∞) ^ m)
      simp only [← ENNReal.coe_pow]
      exact ENNReal.continuous_coe.comp ((continuous_const.add continuous_id).pow m)
    simpa [upperAreaFactor] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hBoth : ∀ᶠ ε : ℝ≥0 in 𝓝[>] (0 : ℝ≥0),
      lowerAreaFactor m ε * a ≤ upperAreaFactor m ε * b ∧
      lowerAreaFactor m ε * b ≤ upperAreaFactor m ε * a := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ≥0) < 1 from zero_lt_one))] with ε hε hεOne
    exact area_global_comparison hS hDiff hRank hInj hε hεOne
  have hTlo (p : ℝ≥0∞) : Tendsto (fun ε => lowerAreaFactor m ε * p) (𝓝[>] (0 : ℝ≥0)) (𝓝 p) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hlo (Or.inl one_ne_zero : (1 : ℝ≥0∞) ≠ 0 ∨ p ≠ ∞)
  have hThi (p : ℝ≥0∞) : Tendsto (fun ε => upperAreaFactor m ε * p) (𝓝[>] (0 : ℝ≥0)) (𝓝 p) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hhi (Or.inl one_ne_zero : (1 : ℝ≥0∞) ≠ 0 ∨ p ≠ ∞)
  exact le_antisymm (le_of_tendsto_of_tendsto (hTlo a) (hThi b) (hBoth.mono fun _ h => h.1))
    (le_of_tendsto_of_tendsto (hTlo b) (hThi a) (hBoth.mono fun _ h => h.2))

end MathLibrary.GeometricMeasureTheory
