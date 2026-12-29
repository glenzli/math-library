import MathLibrary.GeometricMeasureTheory.WeightedCurveLength.ClosedCurveMetricLength

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- For an actual closed Lipschitz curve, the amount by which its parameter
length exceeds the length of its image is the integral of excess visits.
Equality is equivalent to exactly one visit at almost every image point.

Math Workspace anchor: h-851cdf268347f357
-/
theorem curveImageLength_excess_and_eq_iff {a b : ℝ} {n : ℕ} (hab : a ≤ b)
    {γ : Icc a b → 𝔼[n]} {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    let μ : Measure 𝔼[n] := Measure.hausdorffMeasure 1
    let L := eVariationOn (IccExtend hab γ) (Icc a b)
    let N (y : 𝔼[n]) := (closedCurveFiber γ (Icc a b) y).encard.toENNReal
    L.toReal - (μ (range γ)).toReal = (∫⁻ y in range γ, (N y - 1) ∂μ).toReal ∧
    ((μ (range γ)).toReal = L.toReal ↔
      ∀ᵐ y ∂μ.restrict (range γ), (closedCurveFiber γ (Icc a b) y).encard = 1) := by
  dsimp only
  let μ : Measure 𝔼[n] := Measure.hausdorffMeasure 1
  let L := eVariationOn (IccExtend hab γ) (Icc a b)
  let Γ := range γ
  let N (y : 𝔼[n]) := (closedCurveFiber γ (Icc a b) y).encard.toENNReal
  let M : 𝔼[n] → ℝ≥0∞ := Γ.indicator 1
  let D (y : 𝔼[n]) := N y - M y
  change L.toReal - (μ Γ).toReal = (∫⁻ y in Γ, (N y - 1) ∂μ).toReal ∧
    ((μ Γ).toReal = L.toReal ↔ ∀ᵐ y ∂μ.restrict Γ, (closedCurveFiber γ (Icc a b) y).encard = 1)
  haveI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hΓ : MeasurableSet Γ := (isCompact_range hγ.continuous).isClosed.measurableSet
  obtain ⟨hN, hArea⟩ := lipschitz_curve_area_formula_Icc hab hγ measurableSet_Icc subset_rfl
  have hL : L = ∫⁻ y, N y ∂μ := (closedCurve_eVariationOn_eq_lintegral_speed hab hγ).trans hArea
  have hLFin : L ≠ ∞ := by
    unfold L
    rw [closedCurve_eVariationOn_eq_lintegral_speed hab hγ,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_closedCurveSpeed hab hγ measurableSet_Icc subset_rfl)
        (Eventually.of_forall fun _ => norm_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hAtLeast (y : 𝔼[n]) (hy : y ∈ Γ) : 1 ≤ N y := by
    obtain ⟨t, ht⟩ := hy
    rw [← ENat.toENNReal_one]
    exact ENat.toENNReal_mono (Set.one_le_encard_iff_nonempty.mpr ⟨t, t.2, ht⟩)
  have hOutside (y : 𝔼[n]) (hy : y ∉ Γ) : N y = 0 := by
    have he : closedCurveFiber γ (Icc a b) y = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun t ht => hy ⟨t, ht.2⟩
    simp [N, he]
  have hMN (y : 𝔼[n]) : M y ≤ N y := by
    by_cases hy : y ∈ Γ
    · simpa only [M, indicator_of_mem hy, Pi.one_apply] using hAtLeast y hy
    · simp [M, hy]
  have hMMeas : Measurable M := measurable_const.indicator hΓ
  have hD : AEMeasurable D μ := hN.sub hMMeas.aemeasurable
  have hM : ∫⁻ y, M y ∂μ = μ Γ := lintegral_indicator_one hΓ
  have hSplit : L = μ Γ + ∫⁻ y, D y ∂μ := by
    rw [hL, ← hM, ← lintegral_add_left hMMeas D]
    exact lintegral_congr fun y => (add_tsub_cancel_of_le (hMN y)).symm
  have hImgFin : μ Γ ≠ ∞ :=
    ne_top_of_le_ne_top hLFin (hSplit ▸ le_self_add)
  have hDFin : (∫⁻ y, D y ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hLFin (hSplit ▸ le_add_self)
  have hDiff : D = Γ.indicator (fun y => N y - 1) := by
    funext y
    by_cases hy : y ∈ Γ
    · simp [D, M, hy]
    · simp [D, M, hy, hOutside y hy]
  have hReal := congrArg ENNReal.toReal hSplit
  rw [ENNReal.toReal_add hImgFin hDFin] at hReal
  have hZero : (∫⁻ y, D y ∂μ) = 0 ↔
      ∀ᵐ y ∂μ.restrict Γ, (closedCurveFiber γ (Icc a b) y).encard = 1 := by
    rw [lintegral_eq_zero_iff' hD, ae_restrict_iff' hΓ]
    constructor
    · intro he
      filter_upwards [he] with y hy hyΓ
      have hLe : N y ≤ 1 := by
        have hSub : N y - 1 = 0 := by simpa [D, M, hyΓ] using hy
        exact tsub_eq_zero_iff_le.mp hSub
      have hEq := le_antisymm hLe (hAtLeast y hyΓ)
      rw [← ENat.toENNReal_one] at hEq
      exact ENat.toENNReal_inj.mp hEq
    · intro he
      filter_upwards [he] with y hy
      by_cases hyΓ : y ∈ Γ
      · have hCount : N y = 1 := by simp [N, hy hyΓ]
        simp [D, M, hyΓ, hCount]
      · simp [D, M, hyΓ, hOutside y hyΓ]
  constructor
  · rw [← lintegral_indicator hΓ, ← hDiff]
    linarith only [hReal]
  · rw [← hZero]
    constructor
    · intro he
      have hDReal : (∫⁻ y, D y ∂μ).toReal = 0 := by linarith only [hReal, he]
      exact ((ENNReal.toReal_eq_zero_iff _).mp hDReal).resolve_right hDFin
    · intro he
      rw [he, ENNReal.toReal_zero, add_zero] at hReal
      exact hReal.symm

end MathLibrary.GeometricMeasureTheory
