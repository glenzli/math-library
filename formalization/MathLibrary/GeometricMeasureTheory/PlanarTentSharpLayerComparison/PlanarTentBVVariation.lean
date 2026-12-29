import MathLibrary.GeometricMeasureTheory.PlanarTentSharpLayerComparison.PlanarTentDiskPairing
import MathLibrary.GeometricMeasureTheory.RieszProjection.PlanarScalarProjection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

open MathLibrary.Analysis MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "γ" => unit_circle_parametrization

private theorem disk_pairing_abs_le {s : ℝ} (hs : 0 < s) {F : Plane → Plane}
    (hF : BVVectorTestAdmissible F) : |planarDiskDivergenceIntegral F s| ≤ 2 * Real.pi * s := by
  have hNorm : ‖∫ θ in 0..(2 * Real.pi), ⟪F (s • γ θ), γ θ⟫_ℝ‖ ≤ 1 * |2 * Real.pi - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [show ‖γ θ‖ = 1 from norm_planeUnitDirection θ, mul_one]
      exact hF.2.2 _)
  have hT : 0 ≤ 2 * Real.pi := by positivity
  simp only [Real.norm_eq_abs, sub_zero, one_mul, abs_of_nonneg hT] at hNorm
  rw [planarDiskDivergenceIntegral, planar_disk_integral_divergence hs hF.1, abs_mul, abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left hNorm hs.le).trans_eq (mul_comm _ _)

private theorem disk_pairing_eq_of_unit_normal {s : ℝ} (hs : 0 < s) {F : Plane → Plane}
    (hF : ContDiff ℝ 1 F) (hNormal : ∀ x, ‖x‖ = s → F x = ‖x‖⁻¹ • x) :
    planarDiskDivergenceIntegral F s = 2 * Real.pi * s := by
  have hFlux (t : ℝ) : ⟪F (s • γ t), γ t⟫_ℝ = 1 := by
    have hγ : ‖γ t‖ = 1 := norm_planeUnitDirection t
    have hLength : ‖s • γ t‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs.le, hγ, mul_one]
    rw [hNormal _ hLength, hLength, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
      real_inner_self_eq_norm_sq, hγ, one_pow]
  rw [planarDiskDivergenceIntegral, planar_disk_integral_divergence hs hF]
  simp [hFlux, mul_comm]

private theorem integrate_disk_circumference {a b : ℝ} :
    (∫ s in a..b, 2 * Real.pi * s) = Real.pi * (b ^ 2 - a ^ 2) := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

private theorem planar_tent_test_upper {R : ℝ} (hR : 0 < R) {F : Plane → Plane}
    (hF : BVVectorTestAdmissible F) :
    (∫ x, planarRadialTent R x * bvEuclideanDivergence F x) ≤ Real.pi * R := by
  obtain ⟨hi, hAverage⟩ := planar_tent_divergence_disk_average hR hF.1
  have hCirc : IntegrableOn (fun s : ℝ => 2 * Real.pi * s) (Ioo 0 R) :=
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  apply (mul_le_mul_iff_right₀ hR).mp
  rw [hAverage]
  calc
    _ ≤ ∫ s in Ioo (0 : ℝ) R, 2 * Real.pi * s := by
      exact setIntegral_mono_on hi hCirc measurableSet_Ioo fun s hs => (abs_le.mp (disk_pairing_abs_le hs.1 hF)).2
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
        integrate_disk_circumference]
      ring

private theorem planar_tent_radial_test_lower {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R)
    {F : Plane → Plane} (hF : BVVectorTestAdmissible F)
    (hNormal : ∀ x, δ ≤ ‖x‖ → ‖x‖ ≤ R → F x = ‖x‖⁻¹ • x) :
    Real.pi * R - 2 * Real.pi * δ ^ 2 / R ≤
      ∫ x, planarRadialTent R x * bvEuclideanDivergence F x := by
  have hR := hδ.trans hδR
  obtain ⟨hi, hAverage⟩ := planar_tent_divergence_disk_average hR hF.1
  have hFull := (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).2 hi
  have hLeft : IntervalIntegrable (planarDiskDivergenceIntegral F) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).2 (hi.mono_set (Ioo_subset_Ioo_right hδR.le))
  have hRight : IntervalIntegrable (planarDiskDivergenceIntegral F) volume δ R :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδR.le).2 (hi.mono_set (Ioo_subset_Ioo_left hδ.le))
  have hL : (∫ s in (0 : ℝ)..δ, -(2 * Real.pi * s)) ≤ ∫ s in (0 : ℝ)..δ, planarDiskDivergenceIntegral F s := by
    have hC : Continuous (fun s : ℝ => -(2 * Real.pi * s)) := (continuous_const.mul continuous_id).neg
    apply intervalIntegral.integral_mono_on hδ.le (hC.intervalIntegrable _ _) hLeft
    intro s hs
    by_cases h0 : s = 0
    · subst s
      simp [planarDiskDivergenceIntegral]
    · exact (abs_le.mp (disk_pairing_abs_le (lt_of_le_of_ne hs.1 (Ne.symm h0)) hF)).1
  have hU : (∫ s in δ..R, planarDiskDivergenceIntegral F s) = ∫ s in δ..R, 2 * Real.pi * s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc δ R := by simpa only [uIcc_of_le hδR.le] using hs
    exact disk_pairing_eq_of_unit_normal (hδ.trans_le hs'.1) hF.1
      (fun x hx => hNormal x (hx.symm ▸ hs'.1) (hx.symm ▸ hs'.2))
  have hBound : Real.pi * R ^ 2 - 2 * Real.pi * δ ^ 2 ≤ ∫ s in Ioo (0 : ℝ) R, planarDiskDivergenceIntegral F s := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      ← intervalIntegral.integral_add_adjacent_intervals hLeft hRight, hU,
      integrate_disk_circumference]
    rw [intervalIntegral.integral_neg, integrate_disk_circumference] at hL
    linarith
  have hAlg : R * (Real.pi * R - 2 * Real.pi * δ ^ 2 / R) = Real.pi * R ^ 2 - 2 * Real.pi * δ ^ 2 := by
    field_simp [hR.ne']
  apply (mul_le_mul_iff_right₀ hR).mp
  rwa [hAlg, hAverage]

/-- The exact distributional total variation of the genuine planar conical tent.
The lower bound uses smooth unit-bounded tests saturating every layer outside
an arbitrarily small central disk. -/
theorem planar_radial_tent_distributional_variation {R : ℝ} (hR : 0 < R) :
    euclideanDistributionalVariation (planarRadialTent R) = ENNReal.ofReal (Real.pi * R) := by
  let V := euclideanDistributionalVariation (planarRadialTent R)
  have hUpper : V ≤ ENNReal.ofReal (Real.pi * R) := by
    apply iSup_le
    intro F
    exact ENNReal.ofReal_le_ofReal (planar_tent_test_upper hR F.property)
  have hFin : V ≠ ∞ := ne_of_lt (hUpper.trans_lt ENNReal.ofReal_lt_top)
  have hLower : Real.pi * R ≤ V.toReal := by
    by_contra! h
    let ε := Real.pi * R - V.toReal
    have hε : 0 < ε := sub_pos.mpr h
    have hπ : 0 < Real.pi := Real.pi_pos
    let δ := min (R / 2) (ε / (4 * Real.pi))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hHalf : δ ≤ R / 2 := min_le_left _ _
    have hδR : δ < R := hHalf.trans_lt (by linarith only [hR])
    have hδsmall : δ ≤ ε / (4 * Real.pi) := min_le_right _ _
    obtain ⟨F, hSmooth, hSupport, hUnit, hNormal⟩ := exists_nested_disks_radial_test hδ hδR.le
    let f : {F : Plane → Plane // BVVectorTestAdmissible F} :=
      ⟨F, hSmooth.of_le (by norm_num), hSupport, hUnit⟩
    have hTest : ENNReal.ofReal (∫ x, planarRadialTent R x * bvEuclideanDivergence F x) ≤ V :=
      le_iSup (fun F : {F : Plane → Plane // BVVectorTestAdmissible F} =>
        ENNReal.ofReal (∫ x, planarRadialTent R x * bvEuclideanDivergence F.val x)) f
    have hSemi : Real.pi * R - 2 * Real.pi * δ ^ 2 / R ≤ V.toReal := by
      refine (planar_tent_radial_test_lower hδ hδR f.property hNormal).trans ?_
      have hReal := ENNReal.toReal_mono hFin hTest
      rw [ENNReal.toReal_ofReal'] at hReal
      exact (le_max_left _ _).trans hReal
    have hEstimate : 2 * Real.pi * δ ^ 2 / R ≤ ε / 2 := by
      calc
        _ ≤ 2 * Real.pi * (δ * R) / R := by
          apply div_le_div_of_nonneg_right _ hR.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left hδR.le hδ.le
        _ = 2 * Real.pi * δ := by field_simp [hR.ne']
        _ ≤ ε / 2 := by
          have hSmall := (le_div_iff₀ (show 0 < 4 * Real.pi by positivity)).mp hδsmall
          linarith only [hSmall]
    change 0 < Real.pi * R - V.toReal at hε
    change 2 * Real.pi * δ ^ 2 / R ≤ (Real.pi * R - V.toReal) / 2 at hEstimate
    linarith only [hSemi, hEstimate, hε]
  refine le_antisymm hUpper ?_
  change ENNReal.ofReal (Real.pi * R) ≤ V
  rw [← ENNReal.ofReal_toReal hFin]
  exact ENNReal.ofReal_le_ofReal hLower

end MathLibrary.GeometricMeasureTheory
