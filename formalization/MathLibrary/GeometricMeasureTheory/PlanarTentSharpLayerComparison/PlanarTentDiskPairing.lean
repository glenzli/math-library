import MathLibrary.GeometricMeasureTheory.PlanarTentSharpLayerComparison.PlanarRadialTent
import MathLibrary.GeometricMeasureTheory.NestedDisksVariation.NestedDisksVariation
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "disk[" R "]" => ball (0 : Plane) R

/-- Actual Lebesgue divergence integral over an open disk. -/
def planarDiskDivergenceIntegral (F : Plane → Plane) (s : ℝ) : ℝ :=
  ∫ x in disk[s], bvEuclideanDivergence F x

private theorem scaled_tent_eq_radial_interval_measure {R : ℝ} (hR : 0 < R) (x : Plane) :
    R * planarRadialTent R x = volume.real (Ioo ‖x‖ R) := by
  rw [planarRadialTent, mul_max_of_nonneg _ _ hR.le, measureReal_def, Real.volume_Ioo, mul_zero,
    ENNReal.toReal_ofReal']
  congr 1
  field_simp [hR.ne']

/-- The true distributional pairing of the planar tent is the averaged pairing
of its disk layers. The required integrability follows from their common bounded support. -/
theorem planar_tent_divergence_disk_average {R : ℝ} (hR : 0 < R) {F : Plane → Plane}
    (hF : ContDiff ℝ 1 F) :
    IntegrableOn (planarDiskDivergenceIntegral F) (Ioo 0 R) ∧
      R * (∫ x, planarRadialTent R x * bvEuclideanDivergence F x) =
        ∫ s in Ioo 0 R, planarDiskDivergenceIntegral F s := by
  let S : Set (ℝ × Plane) := {p | p.1 ∈ Ioo 0 R ∧ ‖p.2‖ < p.1}
  let G : ℝ × Plane → ℝ := S.indicator (fun p => bvEuclideanDivergence F p.2)
  have hS : MeasurableSet S :=
    (measurable_fst measurableSet_Ioo).inter (measurableSet_lt measurable_snd.norm measurable_fst)
  have hDiv : Continuous (bvEuclideanDivergence F) := by
    simp only [funext (bv_euclidean_divergence_eq_sum F)]
    exact continuous_finset_sum _ fun i _ => continuous_const.inner
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hSub : S ⊆ Icc 0 R ×ˢ closedBall (0 : Plane) R := by
    rintro ⟨s,x⟩ hx
    change s ∈ Ioo 0 R ∧ ‖x‖ < s at hx
    exact ⟨Ioo_subset_Icc_self hx.1, by
      rw [mem_closedBall, dist_zero_right]
      exact hx.2.le.trans hx.1.2.le⟩
  have hG : Integrable G ((volume : Measure ℝ).prod (volume : Measure Plane)) :=
    (((hDiv.comp continuous_snd).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set hSub).integrable_indicator hS
  have hBall (s : ℝ) : (∫ x, G (s, x)) = (Ioo 0 R).indicator (planarDiskDivergenceIntegral F) s := by
    by_cases hs : s ∈ Ioo 0 R
    · rw [indicator_of_mem hs, planarDiskDivergenceIntegral, ← integral_indicator measurableSet_ball]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        have hEq : (s, x) ∈ S ↔ x ∈ disk[s] := by
          change (s ∈ Ioo 0 R ∧ ‖x‖ < s) ↔ dist x 0 < s
          simp [hs, dist_zero_right]
        change S.indicator (fun p => bvEuclideanDivergence F p.2) (s, x) =
          (disk[s]).indicator (bvEuclideanDivergence F) x
        by_cases hx : x ∈ disk[s]
        · rw [indicator_of_mem (hEq.mpr hx), indicator_of_mem hx]
        · rw [indicator_of_notMem (mt hEq.mp hx), indicator_of_notMem hx]
    · rw [indicator_of_notMem hs, ← integral_zero (μ := volume) (α := Plane) (G := ℝ)]
      apply integral_congr_ae
      exact ae_of_all _ fun x => indicator_of_notMem (show (s, x) ∉ S from fun h => hs h.1) _
  have hRadial (x : Plane) : (∫ s, G (s, x)) = R * (planarRadialTent R x * bvEuclideanDivergence F x) := by
    have hEq : (fun s : ℝ => G (s, x)) = (Ioo ‖x‖ R).indicator (fun _ => bvEuclideanDivergence F x) := by
      funext s
      have hMem : (s, x) ∈ S ↔ s ∈ Ioo ‖x‖ R := by
        change (0 < s ∧ s < R) ∧ ‖x‖ < s ↔ ‖x‖ < s ∧ s < R
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(norm_nonneg x).trans_lt h.1, h.2⟩, h.1⟩⟩
      by_cases hs : s ∈ Ioo ‖x‖ R
      · rw [show G (s, x) = S.indicator (fun p => bvEuclideanDivergence F p.2) (s, x) from rfl, indicator_of_mem (hMem.mpr hs), indicator_of_mem hs]
      · rw [show G (s, x) = S.indicator (fun p => bvEuclideanDivergence F p.2) (s, x) from rfl, indicator_of_notMem (mt hMem.mp hs), indicator_of_notMem hs]
    rw [hEq, integral_indicator_const _ measurableSet_Ioo, smul_eq_mul,
      ← scaled_tent_eq_radial_interval_measure hR, mul_assoc]
  refine ⟨?_, ?_⟩
  · have h := hG.integral_prod_left
    simp_rw [hBall, integrable_indicator_iff measurableSet_Ioo] at h
    exact h
  · have h := (integral_prod_symm G hG).symm.trans (integral_prod G hG)
    simp_rw [hRadial, hBall, integral_const_mul, integral_indicator measurableSet_Ioo] at h
    exact h

end MathLibrary.GeometricMeasureTheory
