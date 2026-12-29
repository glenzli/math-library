import MathLibrary.GeometricMeasureTheory.RectifiablePieceBlowup.RectifiableOnePieceBlowup
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "Plane" => 𝔼[2]
local notation "H₁" => Measure.hausdorffMeasure 1

/-- Express the existing single-piece area formula on the restricted parameter measure and with any
almost-everywhere equal speed. The map is the original curve. -/
theorem BilipschitzCurvePiece.map_restrict_weight_eq_image_length
    {n : ℕ} {γ : ℝ → 𝔼[n]} {a b : ℝ} {A : Set ℝ} (P : BilipschitzCurvePiece γ a b A)
    {w : ℝ → ℝ} (hW : (fun t => ‖deriv γ t‖) =ᵐ[(volume : Measure ℝ).restrict A] w) :
    Measure.map γ (((volume : Measure ℝ).restrict A).withDensity (fun t => ENNReal.ofReal (w t))) =
      (H₁ : Measure 𝔼[n]).restrict (γ '' A) := by
  have hρ : (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (curvePieceSpeedDensity γ A t)) =
      ((volume : Measure ℝ).restrict A).withDensity (fun t => ENNReal.ofReal (w t)) := by
    have hIndicator : (fun t => ENNReal.ofReal (curvePieceSpeedDensity γ A t)) =
        A.indicator (fun t => ENNReal.ofReal ‖deriv γ t‖) := by
      funext t
      by_cases ht : t ∈ A <;> simp [curvePieceSpeedDensity, ht]
    rw [hIndicator, withDensity_indicator P.measurableSet]
    exact withDensity_congr_ae (hW.mono fun _ h => congrArg ENNReal.ofReal h)
  rw [← P.map_speedDensity_eq_image_length, hρ]
  apply Measure.map_congr
  exact ((ae_restrict_mem P.measurableSet).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le).mono fun _ ht => (P.clippedCurve_eq (P.subset_interval ht)).symm

/-- Rescale the actual integral on a closed unit interval. This form keeps
both the real measure and the image of the interval visible. -/
theorem integral_Icc_unit_div_eq_rescale (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ s in Icc (0 : ℝ) 1, g s) / r = ∫ u in Icc (0 : ℝ) r⁻¹, g (r*u) := by
  let F := (Icc (0 : ℝ) 1).indicator g
  have hScale : (fun u : ℝ => F (r*u)) = (Icc (0 : ℝ) r⁻¹).indicator (fun u => g (r*u)) := by
    funext u
    have hLower : 0 ≤ r*u ↔ 0 ≤ u := by
      constructor
      · intro h
        by_contra! hn
        exact (mul_neg_of_pos_of_neg hr hn).not_ge h
      · exact mul_nonneg hr.le
    have hUpper : r*u ≤ 1 ↔ u ≤ r⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hr, mul_comm u r]
    have hMem : r*u ∈ Icc (0 : ℝ) 1 ↔ u ∈ Icc (0 : ℝ) r⁻¹ := and_congr hLower hUpper
    by_cases hu : u ∈ Icc (0 : ℝ) r⁻¹
    · simp only [F, indicator_of_mem hu, indicator_of_mem (hMem.mpr hu)]
    · simp only [F, indicator_of_notMem hu, indicator_of_notMem (fun h => hu (hMem.mp h))]
  have hSubst := Measure.integral_comp_mul_left F r
  rw [hScale, integral_indicator measurableSet_Icc, abs_of_pos (inv_pos.mpr hr), smul_eq_mul,
    show F = (Icc (0 : ℝ) 1).indicator g from rfl, integral_indicator measurableSet_Icc] at hSubst
  simpa only [div_eq_mul_inv, mul_comm] using hSubst.symm

/-- The horizontal coordinate axis parametrized with unit speed. -/
noncomputable def cuspAxisParam (s : ℝ) : Plane := EuclideanSpace.single 0 s

theorem cuspAxisParam_isometry : Isometry cuspAxisParam :=
  Isometry.of_dist_eq fun s t => PiLp.dist_single_same 2 (fun _ : Fin 2 => ℝ) 0 s t

/-- The physical right half-axis, including its Hausdorff-null endpoint. -/
noncomputable def cuspRightAxis : Set Plane := cuspAxisParam '' Ici (0 : ℝ)

/-- Transport Lebesgue measure on any Borel subset of the horizontal axis parameter through its isometry. -/
theorem cusp_axis_map_length (S : Set ℝ) :
    Measure.map cuspAxisParam ((volume : Measure ℝ).restrict S) =
      (H₁ : Measure Plane).restrict (cuspAxisParam '' S) := by
  ext B hB
  have hPre := cuspAxisParam_isometry.continuous.measurable hB
  rw [Measure.map_apply cuspAxisParam_isometry.continuous.measurable hB, Measure.restrict_apply hPre,
    ← hausdorffMeasure_real, ← cuspAxisParam_isometry.hausdorffMeasure_image (Or.inl zero_le_one),
    Measure.restrict_apply hB, inter_comm (cuspAxisParam ⁻¹' B), image_inter_preimage,
    inter_comm (cuspAxisParam '' S)]

/-- The endpoint limit in scalar coordinates is the actual Hausdorff integral on the right ray. -/
theorem integral_cuspRightAxis (φ : Plane → ℝ) (hφ : Continuous φ) :
    (∫ u in Ici (0 : ℝ), φ (WithLp.toLp 2 ![u,0])) = ∫ z in cuspRightAxis, φ z ∂(H₁ : Measure Plane) := by
  have hCoord (u : ℝ) : cuspAxisParam u = WithLp.toLp 2 ![u,0] := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [cuspAxisParam]
  simp_rw [← hCoord]
  rw [cuspRightAxis, ← cusp_axis_map_length (Ici (0 : ℝ)),
    integral_map_of_stronglyMeasurable cuspAxisParam_isometry.continuous.measurable hφ.stronglyMeasurable]

end MathLibrary.GeometricMeasureTheory
