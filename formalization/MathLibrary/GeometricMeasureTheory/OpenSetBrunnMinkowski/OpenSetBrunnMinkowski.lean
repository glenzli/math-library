import MathLibrary.GeometricMeasureTheory.OpenSetBrunnMinkowski.OpenBoxInequalityLimit
import MathLibrary.GeometricMeasureTheory.OpenSetBrunnMinkowski.EuclideanMinkowskiCoordinates
import MathLibrary.GeometricMeasureTheory.OpenSetBrunnMinkowski.MinkowskiUnitVolume
import MathLibrary.GeometricMeasureTheory.PrekopaLeindlerTensor.GridStepPrekopaLeindler
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal Pointwise

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

private theorem finite_open_box_minkowski_geometric_volume {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hA : FiniteOpenBoxUnion A) (hB : FiniteOpenBoxUnion B) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (volume A).toReal ^ (1 - t) * (volume B).toReal ^ t ≤ (volume ((1 - t) • A + t • B)).toReal := by
  have hSum := hA.weighted_minkowski_add hB ht
  have hIntegral := integral_rpow_mul_le_of_euclideanGridStep (t := t) ht.1 ht.2
    hA.euclideanGridStep_indicator hB.euclideanGridStep_indicator hSum.euclideanGridStep_indicator
    (weighted_minkowski_indicator_dominates ht)
  simpa only [integral_indicator_const (1 : ℝ) hA.isOpen.measurableSet,
    integral_indicator_const (1 : ℝ) hB.isOpen.measurableSet,
    integral_indicator_const (1 : ℝ) hSum.isOpen.measurableSet, measureReal_def,
    smul_eq_mul, mul_one] using hIntegral

/-- The geometric lower bound for the volume of the actual weighted Minkowski
sum of two bounded open Euclidean sets. The underlying product-coordinate
inequality is supplied by the proved grid Prékopa–Leindler theorem.

Math Workspace anchor: h-586324c83632d895
-/
theorem euclidean_open_minkowski_geometric_volume {d : ℕ} {A B : Set 𝔼[d]}
    (hOpenA : IsOpen A) (hOpenB : IsOpen B) (hBoundedA : Bornology.IsBounded A)
    (hBoundedB : Bornology.IsBounded B) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (volume A).toReal ^ (1 - t) * (volume B).toReal ^ t ≤ (volume ((1 - t) • A + t • B)).toReal := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hPi := open_minkowski_geometric_volume_of_finite_boxes
    (e.isOpenMap _ hOpenA) (e.isOpenMap _ hOpenB)
    (e.toContinuousLinearMap.lipschitz.isBounded_image hBoundedA)
    (e.toContinuousLinearMap.lipschitz.isBounded_image hBoundedB) ht
    (fun hS hT => finite_open_box_minkowski_geometric_volume hS hT ht)
  change (volume ((WithLp.ofLp : 𝔼[d] → Fin d → ℝ) '' A)).toReal ^ (1 - t) *
      (volume ((WithLp.ofLp : 𝔼[d] → Fin d → ℝ) '' B)).toReal ^ t ≤
      (volume ((1 - t) • ((WithLp.ofLp : 𝔼[d] → Fin d → ℝ) '' A) +
        t • ((WithLp.ofLp : 𝔼[d] → Fin d → ℝ) '' B))).toReal at hPi
  rw [← minkowski_euclidean_coordinates_weighted_sum A B (1 - t) t,
    minkowski_euclidean_coordinates_volume A, minkowski_euclidean_coordinates_volume B,
    minkowski_euclidean_coordinates_volume ((1 - t) • A + t • B)] at hPi
  exact hPi

/-- Brunn–Minkowski for actual nonempty bounded open subsets in positive
Euclidean dimension. The chosen weight comes from the two volume roots.

Math Workspace anchor: h-586324c83632d895
-/
theorem open_set_brunn_minkowski {d : ℕ} (hd : 0 < d) {A B : Set 𝔼[d]}
    (hOpenA : IsOpen A) (hOpenB : IsOpen B) (hBoundedA : Bornology.IsBounded A)
    (hBoundedB : Bornology.IsBounded B) (hNonemptyA : A.Nonempty) (hNonemptyB : B.Nonempty) :
    minkowskiVolumeRoot A + minkowskiVolumeRoot B ≤ minkowskiVolumeRoot (A + B) := by
  obtain ⟨ha, hOpenA₁, hBoundedA₁, _, hVolumeA₁⟩ :=
    minkowski_open_set_unit_volume hd hOpenA hBoundedA hNonemptyA
  obtain ⟨hb, hOpenB₁, hBoundedB₁, _, hVolumeB₁⟩ :=
    minkowski_open_set_unit_volume hd hOpenB hBoundedB hNonemptyB
  obtain ⟨ht, hSum⟩ := minkowski_normalized_weighted_sum A B ha hb
  have hVolume := euclidean_open_minkowski_geometric_volume hOpenA₁ hOpenB₁ hBoundedA₁ hBoundedB₁ ht
  rw [hVolumeA₁, hVolumeB₁, ENNReal.toReal_one, Real.one_rpow, Real.one_rpow, one_mul, hSum] at hVolume
  exact minkowski_le_volume_root_of_dilated_volume hd (add_pos ha hb) hVolume

/-- The weighted Brunn–Minkowski inequality for the same actual open sets.

Math Workspace anchor: h-586324c83632d895
-/
theorem open_set_weighted_brunn_minkowski {d : ℕ} (hd : 0 < d) {A B : Set 𝔼[d]}
    (hOpenA : IsOpen A) (hOpenB : IsOpen B) (hBoundedA : Bornology.IsBounded A)
    (hBoundedB : Bornology.IsBounded B) (hNonemptyA : A.Nonempty) (hNonemptyB : B.Nonempty)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - t) * minkowskiVolumeRoot A + t * minkowskiVolumeRoot B ≤
      minkowskiVolumeRoot ((1 - t) • A + t • B) := by
  have hs : 0 < 1 - t := sub_pos.mpr ht.2
  have hA := minkowski_volume_root_homothety hd (0 : 𝔼[d]) hs A
  have hB := minkowski_volume_root_homothety hd (0 : 𝔼[d]) ht.1 B
  simp only [zero_vadd] at hA hB
  have hBound := open_set_brunn_minkowski hd (hOpenA.smul₀ hs.ne') (hOpenB.smul₀ ht.1.ne')
    (hBoundedA.smul₀ (1 - t)) (hBoundedB.smul₀ t) hNonemptyA.smul_set hNonemptyB.smul_set
  rwa [hA, hB] at hBound

end MathLibrary.GeometricMeasureTheory
