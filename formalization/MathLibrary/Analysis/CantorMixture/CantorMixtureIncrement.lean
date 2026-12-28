import MathLibrary.Analysis.CantorMixture.CantorMixtureInverse

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ENNReal NNReal

/-- On the unit interval, the source mixture's increment measure splits into the two
normalized measures appearing in its definition.

Math Workspace anchor: h-ae8b4e5bec626039
-/
theorem cantorMixture_increment_measure {β : ℝ≥0} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    monotoneIntervalMeasure zero_le_one (continuous_cantorMixture β).continuousOn
      ((strictMono_cantorMixture hβ₀ hβ₁).strictMonoOn (Icc 0 1)) =
        β • (volume : Measure ℝ).restrict (Icc 0 1) + (1 - β) • ternaryCantorMeasure := by
  let Φ : StieltjesFunction ℝ := β • StieltjesFunction.id + (1 - β) • ternaryCantorStaircase
  have hΦ (x : ℝ) : Φ x = cantorMixture β x := by
    change (β : ℝ) * x + (↑(1 - β) : ℝ) * ternaryCantorStaircase x = cantorMixture β x
    rw [NNReal.coe_sub hβ₁.le, NNReal.coe_one, cantorMixture]
  have hSplit : Φ.measure = β • (volume : Measure ℝ) + (1 - β) • ternaryCantorMeasure := by
    dsimp only [Φ]
    rw [StieltjesFunction.measure_add, StieltjesFunction.measure_smul, StieltjesFunction.measure_smul,
      ← Real.volume_eq_stieltjes_id, measure_ternaryCantorStaircase]
  let hCont : ContinuousOn (cantorMixture β) (Icc 0 1) := (continuous_cantorMixture β).continuousOn
  let hStrict : StrictMonoOn (cantorMixture β) (Icc 0 1) := ((strictMono_cantorMixture hβ₀ hβ₁).strictMonoOn (Icc 0 1))
  let ν := monotoneIntervalMeasure zero_le_one hCont hStrict
  letI : IsFiniteMeasure ν := ⟨by
    change monotoneIntervalMeasure zero_le_one hCont hStrict univ < ⊤
    rw [monotoneIntervalMeasure_univ]
    exact ENNReal.ofReal_lt_top⟩
  have hUnitMass : ν (Ioc 0 1) = ν univ := by
    change monotoneIntervalMeasure zero_le_one hCont hStrict (Ioc 0 1) = _
    rw [monotoneIntervalMeasure_Ioc zero_le_one hCont hStrict
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one]
    exact (monotoneIntervalMeasure_univ zero_le_one hCont hStrict).symm
  have hν : ν.restrict (Ioc 0 1) = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply ae_iff.mpr
    change ν (Ioc 0 1)ᶜ = 0
    rw [measure_compl measurableSet_Ioc (measure_ne_top ν _), hUnitMass, tsub_self]
  have hLocal : ν = Φ.measure.restrict (Ioc 0 1) := by
    apply Measure.ext_of_Ioc ν _
    intro s t _
    have hIntersect : Ioc s t ∩ Ioc (0 : ℝ) 1 = Ioc (max s 0) (min t 1) := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, max_lt_iff, le_min_iff]
      tauto
    rw [← hν, Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc, hIntersect]
    by_cases hOrd : max s 0 ≤ min t 1
    · have hS : max s 0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, hOrd.trans (min_le_right _ _)⟩
      have hT : min t 1 ∈ Icc (0 : ℝ) 1 := ⟨(le_max_right _ _).trans hOrd, min_le_right _ _⟩
      change monotoneIntervalMeasure zero_le_one hCont hStrict (Ioc (max s 0) (min t 1)) = _
      rw [monotoneIntervalMeasure_Ioc zero_le_one hCont hStrict hS hT hOrd, Φ.measure_Ioc, hΦ, hΦ]
    · have hEmpty : Ioc (max s 0) (min t 1) = ∅ := Ioc_eq_empty (fun hlt => hOrd hlt.le)
      rw [hEmpty, measure_empty, measure_empty]
  have hC : ternaryCantorMeasure.restrict (Ioc 0 1) = ternaryCantorMeasure := by
    apply Measure.restrict_eq_self_of_ae_mem
    have hK : ∀ᵐ x ∂ternaryCantorMeasure, x ∈ cantorSet := ae_iff.mpr ternaryCantorMeasure_complement
    have hZero : ∀ᵐ x ∂ternaryCantorMeasure, x ≠ 0 := ae_iff.mpr (by
      simpa only [not_not] using ternaryCantorMeasure_singleton 0)
    filter_upwards [hK, hZero] with x hx hx₀
    have hI := cantorSet_subset_unitInterval hx
    exact ⟨lt_of_le_of_ne hI.1 hx₀.symm, hI.2⟩
  have hVol : (volume : Measure ℝ).restrict (Ioc 0 1) = volume.restrict (Icc 0 1) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  change ν = _
  rw [hLocal, hSplit, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul, hVol, hC]

end MathLibrary.Analysis
