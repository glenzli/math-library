import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Lebesgue volume in cylindrical coordinates -/

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

private theorem complex_lintegral_radial_section (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : ℂ, f ‖z‖) =
      ENNReal.ofReal (2 * Real.pi) * (∫⁻ r : ℝ, ENNReal.ofReal r * f r) := by
  let g (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal r * f r
  have hg : Measurable g := ENNReal.measurable_ofReal.mul hf
  have hPolar :
      (∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • f ‖Complex.polarCoord.symm p‖) =
      ∫⁻ p in polarCoord.target, g p.1 := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    change ENNReal.ofReal p.1 * f ‖Complex.polarCoord.symm p‖ = g p.1
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
  have hProduct :
      (∫⁻ p in polarCoord.target, g p.1) =
        ENNReal.ofReal (2 * Real.pi) * (∫⁻ r in Ioi (0 : ℝ), g r) := by
    change (∫⁻ p : ℝ × ℝ, g p.1 ∂((volume : Measure ℝ).prod volume).restrict
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi)) = _
    rw [← Measure.prod_restrict]
    change (∫⁻ p : ℝ × ℝ, (g ∘ Prod.fst) p ∂(volume.restrict (Ioi 0)).prod
      (volume.restrict (Ioo (-Real.pi) Real.pi))) = _
    rw [lintegral_prod _ (hg.comp measurable_fst).aemeasurable]
    change (∫⁻ r in Ioi (0 : ℝ), ∫⁻ _ in Ioo (-Real.pi) Real.pi, g r) = _
    simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, lintegral_mul_const _ hg, mul_comm]
  have hExtend : (∫⁻ r in Ioi (0 : ℝ), g r) = ∫⁻ r, g r := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro r
    by_cases hr : 0 < r
    · exact indicator_of_mem hr g
    · have hz : g r = 0 := by
        change ENNReal.ofReal r * f r = 0
        rw [ENNReal.ofReal_eq_zero.2 (le_of_not_gt hr), zero_mul]
      rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr), hz]
  calc
    (∫⁻ z : ℂ, f ‖z‖) = ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • f ‖Complex.polarCoord.symm p‖ :=
      (Complex.lintegral_comp_polarCoord_symm (fun z : ℂ => f ‖z‖)).symm
    _ = ∫⁻ p in polarCoord.target, g p.1 := hPolar
    _ = ENNReal.ofReal (2 * Real.pi) * (∫⁻ r in Ioi (0 : ℝ), g r) := hProduct
    _ = ENNReal.ofReal (2 * Real.pi) * (∫⁻ r : ℝ, ENNReal.ofReal r * f r) := by rw [hExtend]

private theorem measurable_cylindrical_section :
    Measurable (fun p : ℂ × ℝ => (⟨‖p.1‖, p.2⟩ : ℂ)) :=
  Complex.measurableEquivRealProd.symm.measurable.comp
    ((measurable_norm.comp measurable_fst).prodMk measurable_snd)

private theorem lintegral_cylindrical_section (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p : ℂ × ℝ, f ⟨‖p.1‖, p.2⟩) =
      ENNReal.ofReal (2 * Real.pi) * (∫⁻ z : ℂ, ENNReal.ofReal z.re * f z) := by
  let g (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal p.1 * f ⟨p.1, p.2⟩
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp measurable_fst).mul
    (hf.comp Complex.measurableEquivRealProd.symm.measurable)
  let C := ENNReal.ofReal (2 * Real.pi)
  calc
    (∫⁻ p : ℂ × ℝ, f ⟨‖p.1‖, p.2⟩) =
        ∫⁻ t : ℝ, ∫⁻ z : ℂ, f ⟨‖z‖, t⟩ :=
      lintegral_prod_symm' (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℝ))
        _ (hf.comp measurable_cylindrical_section)
    _ = ∫⁻ t : ℝ, C * (∫⁻ r : ℝ, g (r, t)) := by
      apply lintegral_congr
      intro t
      exact complex_lintegral_radial_section (fun r => f ⟨r, t⟩)
        (hf.comp (Complex.measurableEquivRealProd.symm.measurable.comp
          (measurable_id.prodMk measurable_const)))
    _ = C * (∫⁻ t : ℝ, ∫⁻ r : ℝ, g (r, t)) :=
      lintegral_const_mul' C _ ENNReal.ofReal_ne_top
    _ = C * (∫⁻ p : ℝ × ℝ, g p) :=
      congrArg (C * ·) (lintegral_prod_symm'
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) g hg).symm
    _ = C * (∫⁻ z : ℂ, ENNReal.ofReal z.re * f z) :=
      congrArg (C * ·) ((Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding (fun z => ENNReal.ofReal z.re * f z))

/-- The physical volume of the rotation of a measurable meridian section.
The radial density is \(2\pi\rho\) on the right half-plane and zero elsewhere. -/
theorem volume_cylindrical_section (S : Set ℂ) (hS : MeasurableSet S) :
    (volume : Measure (ℂ × ℝ)) {p | (⟨‖p.1‖, p.2⟩ : ℂ) ∈ S} =
      ENNReal.ofReal (2 * Real.pi) * (∫⁻ z in S, ENNReal.ofReal z.re) := by
  let q (p : ℂ × ℝ) : ℂ := ⟨‖p.1‖, p.2⟩
  let f : ℂ → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  change volume (q ⁻¹' S) = _
  calc
    volume (q ⁻¹' S) = ∫⁻ p, f (q p) := by
      rw [← lintegral_indicator_one (hS.preimage measurable_cylindrical_section)]
      apply lintegral_congr
      intro p
      change (q ⁻¹' S).indicator (1 : (ℂ × ℝ) → ℝ≥0∞) p =
        S.indicator (1 : ℂ → ℝ≥0∞) (q p)
      by_cases hp : q p ∈ S
      · rw [indicator_of_mem (show p ∈ q ⁻¹' S from hp), indicator_of_mem hp]
        rfl
      · rw [indicator_of_notMem (show p ∉ q ⁻¹' S from hp), indicator_of_notMem hp]
    _ = ENNReal.ofReal (2 * Real.pi) * (∫⁻ z : ℂ, ENNReal.ofReal z.re * f z) :=
      lintegral_cylindrical_section f hf
    _ = _ := by
      congr 1
      rw [← lintegral_indicator hS]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ S <;> simp [f, hz]

end MathLibrary.GeometricMeasureTheory
