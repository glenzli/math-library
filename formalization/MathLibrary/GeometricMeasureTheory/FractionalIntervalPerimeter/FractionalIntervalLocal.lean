import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal symmDiff

namespace MathLibrary.GeometricMeasureTheory

local notation "𝟙[" L "]" => Set.indicator (Ioo (0 : ℝ) L) (fun _ : ℝ => (1 : ℝ))

private theorem abs_indicator_sub_eq_symmDiff (A B : Set ℝ) (x : ℝ) :
    |A.indicator (fun _ : ℝ => (1 : ℝ)) x - B.indicator (fun _ : ℝ => (1 : ℝ)) x| =
      (A ∆ B).indicator (fun _ : ℝ => (1 : ℝ)) x := by
  classical
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
    norm_num [Set.indicator, mem_symmDiff, hA, hB]

/-- The translated interval indicator difference is exactly the indicator of
the physical symmetric difference, including at the open endpoints. -/
theorem fractional_interval_translation_abs_eq_indicator (L h x : ℝ) :
    |𝟙[L] (x + h) - 𝟙[L] x| =
      (Ioo (-h) (L - h) ∆ Ioo 0 L).indicator (fun _ : ℝ => (1 : ℝ)) x := by
  have hTranslate : x + h ∈ Ioo 0 L ↔ x ∈ Ioo (-h) (L - h) := by
    simp only [mem_Ioo]
    constructor
    · intro hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hValue : 𝟙[L] (x + h) = (Ioo (-h) (L - h)).indicator (fun _ : ℝ => (1 : ℝ)) x := by
    simp only [Set.indicator, hTranslate]
  rw [hValue, abs_indicator_sub_eq_symmDiff]

private theorem real_measure_interval_inter_translation (L h : ℝ) :
    (volume : Measure ℝ).real (Ioo (-h) (L - h) ∩ Ioo 0 L) = max (L - |h|) 0 := by
  rw [Ioo_inter_Ioo, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal']
  change max (min (L - h) L - max (-h) 0) 0 = max (L - |h|) 0
  by_cases hh : 0 ≤ h
  · rw [min_eq_left (show L - h ≤ L by linarith), max_eq_right (show -h ≤ 0 by linarith),
      abs_of_nonneg hh, sub_zero]
  · have hh' : h < 0 := lt_of_not_ge hh
    rw [min_eq_right (show L ≤ L - h by linarith), max_eq_left (show 0 ≤ -h by linarith), abs_of_neg hh']

private theorem real_measure_interval_translation_symmDiff {L : ℝ} (hL : 0 < L) (h : ℝ) :
    (volume : Measure ℝ).real (Ioo (-h) (L - h) ∆ Ioo 0 L) = 2 * min |h| L := by
  let A := Ioo (-h) (L - h)
  let B := Ioo (0 : ℝ) L
  have hA : MeasurableSet A := measurableSet_Ioo
  have hB : MeasurableSet B := measurableSet_Ioo
  have hAFin : (volume : Measure ℝ) A ≠ ∞ := by
    dsimp only [A]
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hBFin : (volume : Measure ℝ) B ≠ ∞ := by
    dsimp only [B]
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hVolA : (volume : Measure ℝ).real A = L := by
    dsimp only [A]
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hVolB : (volume : Measure ℝ).real B = L := by
    dsimp only [B]
    rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
  have hVolInter := real_measure_interval_inter_translation L h
  change (volume : Measure ℝ).real (A ∩ B) = _ at hVolInter
  have hAB := measureReal_diff_add_inter hB hAFin
  have hBA := measureReal_diff_add_inter hA hBFin
  rw [inter_comm B A] at hBA
  have hMin : L - max (L - |h|) 0 = min |h| L := by
    rcases le_total |h| L with hh | hh
    · rw [max_eq_left (sub_nonneg.mpr hh), min_eq_left hh]
      ring
    · rw [max_eq_right (sub_nonpos.mpr hh), min_eq_right hh, sub_zero]
  change (volume : Measure ℝ).real (A ∆ B) = _
  rw [measureReal_symmDiff_eq hA hB hAFin hBFin]
  linarith

theorem fractional_interval_translation_abs_integrable (L h : ℝ) :
    Integrable (fun x : ℝ => |𝟙[L] (x + h) - 𝟙[L] x|) volume := by
  let A := Ioo (-h) (L - h)
  let B := Ioo (0 : ℝ) L
  have hA : MeasurableSet A := measurableSet_Ioo
  have hB : MeasurableSet B := measurableSet_Ioo
  have hAfin : (volume : Measure ℝ) A < ∞ := by simp [A, Real.volume_Ioo]
  have hBfin : (volume : Measure ℝ) B < ∞ := by simp [B, Real.volume_Ioo]
  have hFinite : (volume : Measure ℝ) (A ∆ B) ≠ ∞ :=
    (measure_ne_top_of_subset symmDiff_subset_union (measure_union_lt_top hAfin hBfin).ne)
  simp_rw [fractional_interval_translation_abs_eq_indicator]
  exact (integrableOn_const hFinite).integrable_indicator (hA.symmDiff hB)

/-- The actual Lebesgue `L¹` translation distance of an open interval, for
all positive, negative, and zero shifts. -/
theorem fractional_interval_translation_l1 {L : ℝ} (hL : 0 < L) (h : ℝ) :
    (∫ x : ℝ, |𝟙[L] (x + h) - 𝟙[L] x|) = 2 * min |h| L := by
  simp_rw [fractional_interval_translation_abs_eq_indicator]
  have hMeas : MeasurableSet (Ioo (-h) (L - h) ∆ Ioo 0 L) := measurableSet_Ioo.symmDiff measurableSet_Ioo
  rw [integral_indicator_const (μ := volume) (1 : ℝ) hMeas, smul_eq_mul, mul_one]
  exact real_measure_interval_translation_symmDiff hL h

/-- The same true distance in the nonnegative integral used by Tonelli. -/
theorem fractional_interval_translation_lintegral {L : ℝ} (hL : 0 < L) (h : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal |𝟙[L] (x + h) - 𝟙[L] x|) = ENNReal.ofReal (2 * min |h| L) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (fractional_interval_translation_abs_integrable L h)
    (Eventually.of_forall fun _ => abs_nonneg _), fractional_interval_translation_l1 hL h]

/-- The source's one-dimensional admissible test fields for variation. -/
def RealPerimeterAdmissible (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, |φ x| ≤ 1

/-- Ordinary one-dimensional perimeter as the variation supremum of the
indicator. The zero field is admissible, so taking the supremum of the
nonnegative real extensions of the signed integrals gives the same value. -/
def realTestPerimeter (E : Set ℝ) : ℝ≥0∞ :=
  ⨆ φ : {φ : ℝ → ℝ // RealPerimeterAdmissible φ}, ENNReal.ofReal (∫ x in E, deriv φ.val x)

theorem integral_Ioo_deriv_eq_endpoints {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ x in Ioo a b, deriv φ x) = φ b - φ a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_deriv_of_contDiffOn_Icc hφ.contDiffOn hab

/-- An admissible genuine `C_c¹` test field attains the opposite signs at the
endpoints of the interval. It is the difference of two bounded smooth bumps. -/
theorem exists_interval_perimeter_admissible_endpoints {L : ℝ} (hL : 0 < L) :
    ∃ φ : ℝ → ℝ, RealPerimeterAdmissible φ ∧ φ 0 = -1 ∧ φ L = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨L / 4, L / 2, by linarith, by linarith⟩
  let g : ContDiffBump L := ⟨L / 4, L / 2, by linarith, by linarith⟩
  refine ⟨fun x => g x - f x, ⟨g.contDiff.sub f.contDiff, g.hasCompactSupport.sub f.hasCompactSupport, ?_⟩, ?_, ?_⟩
  · intro x
    exact abs_le.mpr ⟨by linarith [g.nonneg' x, (f.le_one : f x ≤ 1)],
      by linarith [f.nonneg' x, (g.le_one : g x ≤ 1)]⟩
  · have hf : f 0 = 1 := f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le)
    have hg : g 0 = 0 := g.zero_of_le_dist (by
      change L / 2 ≤ dist (0 : ℝ) L
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hL]
      linarith)
    change g 0 - f 0 = -1
    rw [hg, hf]
    norm_num
  · have hg : g L = 1 := g.one_of_mem_closedBall (mem_closedBall_self g.rIn_pos.le)
    have hf : f L = 0 := f.zero_of_le_dist (by
      change L / 2 ≤ dist L (0 : ℝ)
      rw [Real.dist_eq, sub_zero, abs_of_pos hL]
      linarith)
    change g L - f L = 1
    rw [hg, hf, sub_zero]

/-- The ordinary perimeter defined by the supremum over genuine test fields
is two for the open interval of positive length. -/
theorem real_test_perimeter_interval {L : ℝ} (hL : 0 < L) :
    realTestPerimeter (Ioo (0 : ℝ) L) = 2 := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun φ => ?_
    have hInt : (∫ x in Ioo (0 : ℝ) L, deriv φ.val x) ≤ 2 := by
      rw [integral_Ioo_deriv_eq_endpoints hL.le φ.property.1]
      linarith [(abs_le.mp (φ.property.2.2 0)).1, (abs_le.mp (φ.property.2.2 L)).2]
    exact (ENNReal.ofReal_le_ofReal hInt).trans_eq (by norm_num)
  · obtain ⟨φ, hφ, h0, hEnd⟩ := exists_interval_perimeter_admissible_endpoints hL
    let test : {φ : ℝ → ℝ // RealPerimeterAdmissible φ} := ⟨φ, hφ⟩
    calc
      (2 : ℝ≥0∞) = ENNReal.ofReal (∫ x in Ioo (0 : ℝ) L, deriv test.val x) := by
        rw [integral_Ioo_deriv_eq_endpoints hL.le test.property.1]
        change _ = ENNReal.ofReal (φ L - φ 0)
        rw [hEnd, h0]
        norm_num
      _ ≤ realTestPerimeter (Ioo 0 L) := le_iSup (fun t => ENNReal.ofReal (∫ x in Ioo 0 L, deriv t.val x)) test

end MathLibrary.GeometricMeasureTheory
