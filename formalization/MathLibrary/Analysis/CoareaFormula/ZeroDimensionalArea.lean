import MathLibrary.Analysis.AreaFormula.LipschitzAreaFormula

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem zero_dimensional_gram_jacobian {n : ℕ}
    (A : Space[0] →L[ℝ] Space[n]) : rectangular_gram_jacobian A = 1 := by
  simp [rectangular_gram_jacobian]

private theorem weighted_zero_dimensional_area {n : ℕ} {f : Space[0] → Space[n]}
    {s : Set Space[0]} (w : Space[0] → ℝ≥0∞) :
    AEMeasurable (fun y => ∑' x : {x ∈ s | f x = y}, w x) μHE[0] ∧
      (∫⁻ x in s, w x * ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x))) =
      ∫⁻ y, ∑' x : {x ∈ s | f x = y}, w x ∂μHE[0] := by
  classical
  rcases s.eq_empty_or_nonempty with hEmpty | ⟨x, hx⟩
  · subst s
    have hZero (y : Space[n]) : (∑' x : {x ∈ (∅ : Set Space[0]) | f x = y}, w x) = 0 := by
      letI : IsEmpty {x ∈ (∅ : Set Space[0]) | f x = y} := ⟨fun x => x.2.1⟩
      exact tsum_empty
    simp only [hZero, Measure.restrict_empty, lintegral_zero_measure, lintegral_zero]
    exact ⟨aemeasurable_const, True.intro⟩
  · have h0 : (0 : Space[0]) ∈ s := (Subsingleton.elim x 0) ▸ hx
    have hSingle : s = {(0 : Space[0])} := by
      ext v
      have hv : v = 0 := Subsingleton.elim _ _
      subst v
      simp [h0]
    subst s
    have hVolume : volume ({(0 : Space[0])} : Set Space[0]) = 1 := by
      rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 0,
        Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton]
    have hIndicator : (fun y : Space[n] => ∑' x : {x ∈ ({0} : Set Space[0]) | f x = y}, w x) =
        ({f 0} : Set Space[n]).indicator (fun _ => w 0) := by
      funext y
      by_cases hy : y = f 0
      · subst y
        let point : {x ∈ ({0} : Set Space[0]) | f x = f 0} := ⟨0, mem_singleton _, rfl⟩
        letI : Unique {x ∈ ({0} : Set Space[0]) | f x = f 0} :=
          ⟨⟨point⟩, fun v => Subtype.ext (Subsingleton.elim v.1 point.1)⟩
        have hTsum : (∑' v : {x ∈ ({0} : Set Space[0]) | f x = f 0}, w v.1) = w 0 := by
          exact (tsum_eq_single point (fun v hv => (hv (Subsingleton.elim v point)).elim)).trans rfl
        rw [hTsum, indicator_of_mem (mem_singleton (f 0))]
      · letI : IsEmpty {x ∈ ({0} : Set Space[0]) | f x = y} :=
          ⟨fun v => hy (by simpa only [mem_singleton_iff.mp v.2.1] using v.2.2.symm)⟩
        rw [tsum_empty, indicator_of_notMem (by simpa only [mem_singleton_iff] using hy)]
    refine ⟨(measurable_const.indicator (measurableSet_singleton _)).aemeasurable.congr
      (Filter.Eventually.of_forall fun y => congrFun hIndicator.symm y), ?_⟩
    rw [hIndicator, lintegral_indicator_const (measurableSet_singleton _),
      Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton, mul_one]
    have hW : ∀ v ∈ ({0} : Set Space[0]),
        w v * ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f v)) = w 0 := by
      intro v hv
      rw [mem_singleton_iff.mp hv, zero_dimensional_gram_jacobian, ENNReal.ofReal_one, mul_one]
    rw [setLIntegral_congr_fun (measurableSet_singleton _) hW, setLIntegral_const, hVolume, mul_one]

/-- The weighted Lipschitz area formula, including a zero-dimensional source. -/
theorem lipschitz_area_formula_weighted_all_dimensions {m n : ℕ}
    {f : Space[m] → Space[n]} {U s : Set Space[m]} {K : ℝ≥0}
    (hU : IsOpen U) (hf : LipschitzOnWith K f U) (hs : s ⊆ U) (hS : MeasurableSet s)
    {w : Space[m] → ℝ≥0∞} (hw : Measurable w) :
    AEMeasurable (fun y => ∑' x : {x ∈ s | f x = y}, w x) μHE[m] ∧
      (∫⁻ x in s, w x * ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x))) =
      ∫⁻ y, ∑' x : {x ∈ s | f x = y}, w x ∂μHE[m] := by
  cases m with
  | zero => exact weighted_zero_dimensional_area w
  | succ d => exact lipschitz_area_formula_weighted (Nat.succ_pos d) hU hf hs hS hw

end
end MathLibrary.Analysis
