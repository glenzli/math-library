import MathLibrary.Probability.WeakConvergence.CdfLimits

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace MathLibrary.Probability.WeakConvergence

/-- Pointwise convergence at the continuity points of a continuous CDF is uniform on ℝ.
A finite cover by intervals controls the central region and two CDF cutoffs control the tails. -/
theorem uniform_error_of_continuous_cdf {laws : ℕ → ProbabilityMeasure ℝ} {law : ProbabilityMeasure ℝ}
    (hF : Continuous (cdf (law : Measure ℝ))) (h : CdfConverges laws atTop law)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ, |cdf (laws n : Measure ℝ) t - cdf (law : Measure ℝ) t| < ε := by
  classical
  let F (t : ℝ) := cdf (law : Measure ℝ) t
  let G (n : ℕ) (t : ℝ) := cdf (laws n : Measure ℝ) t
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hMono : Monotone F := monotone_cdf _
  have hMonGn (n : ℕ) : Monotone (G n) := monotone_cdf _
  have hClose (t : ℝ) : ∀ᶠ n in atTop, |G n t - F t| < δ := by
    have hT := h t hF.continuousAt
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hT) δ hδ
  obtain ⟨a₀,hA₀⟩ := eventually_atBot.mp ((tendsto_cdf_atBot (law : Measure ℝ)).eventually (Iio_mem_nhds hδ))
  obtain ⟨b₀,hB₀⟩ := eventually_atTop.mp ((tendsto_cdf_atTop (law : Measure ℝ)).eventually
    (Ioi_mem_nhds (show (1 : ℝ) - δ < 1 by linarith)))
  let a := min a₀ 0
  let b := max b₀ 0
  have hA : F a < δ := hA₀ a (min_le_left _ _)
  have hB : 1 - δ < F b := hB₀ b (le_max_left _ _)
  have hl (x : ℝ) : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Icc (x-r) (x+r), |F y - F x| < δ := by
    have hCont : ContinuousAt F x := hF.continuousAt
    obtain ⟨η,hη,hηProp⟩ := Metric.continuousAt_iff.mp hCont δ hδ
    refine ⟨η/2,by positivity,?_⟩
    intro y hy
    have hdist : dist y x < η := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    simpa only [Real.dist_eq] using hηProp hdist
  choose r hr hRadius using hl
  let U (x : ℝ) := Ioo (x-r x) (x+r x)
  have hCov : Icc a b ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,show x-r x < x ∧ x < x+r x from ⟨by linarith [hr x],by linarith [hr x]⟩⟩
  obtain ⟨K,hK⟩ := (isCompact_Icc : IsCompact (Icc a b)).elim_finite_subcover U (fun _ => isOpen_Ioo) hCov
  have hSelection : ∀ᶠ n in atTop, ∀ x ∈ K,
      |G n (x-r x) - F (x-r x)| < δ ∧ |G n (x+r x) - F (x+r x)| < δ :=
    (eventually_all_finset K).mpr (fun x _ => (hClose (x-r x)).and (hClose (x+r x)))
  filter_upwards [hClose a,hClose b,hSelection] with n hna hnb hKn
  intro t
  change |G n t - F t| < ε
  have hF0 (x : ℝ) : 0 ≤ F x := cdf_nonneg _ _
  have hF1 (x : ℝ) : F x ≤ 1 := cdf_le_one _ _
  have hG0 (x : ℝ) : 0 ≤ G n x := cdf_nonneg _ _
  have hG1 (x : ℝ) : G n x ≤ 1 := cdf_le_one _ _
  by_cases hta : t < a
  · rw [abs_lt] at hna ⊢
    exact ⟨by dsimp [δ] at *; linarith [hG0 t,hMono hta.le],
      by dsimp [δ] at *; linarith [hF0 t,hMonGn n hta.le]⟩
  · by_cases htb : b < t
    · rw [abs_lt] at hnb ⊢
      exact ⟨by dsimp [δ] at *; linarith [hF1 t,hMonGn n htb.le],
        by dsimp [δ] at *; linarith [hG1 t,hMono htb.le]⟩
    · obtain ⟨x,hxK,hx⟩ := mem_iUnion₂.mp (hK ⟨le_of_not_gt hta,le_of_not_gt htb⟩)
      have hx' : x-r x < t ∧ t < x+r x := hx
      have hx0 := hRadius x (x-r x) ⟨le_rfl,by linarith [hr x]⟩
      have hx1 := hRadius x (x+r x) ⟨by linarith [hr x],le_rfl⟩
      obtain ⟨hg0,hg1⟩ := hKn x hxK
      rw [abs_lt] at hx0 hx1 hg0 hg1 ⊢
      exact ⟨by dsimp [δ] at *; linarith [hMonGn n hx'.1.le,hMono hx'.2.le],
        by dsimp [δ] at *; linarith [hMonGn n hx'.2.le,hMono hx'.1.le]⟩

/-- The supremum over all real thresholds tends to zero, including both unbounded tails. -/
theorem tendsto_sup_cdf_error {laws : ℕ → ProbabilityMeasure ℝ} {law : ProbabilityMeasure ℝ}
    (hF : Continuous (cdf (law : Measure ℝ))) (h : CdfConverges laws atTop law) :
    Tendsto (fun n => sSup (Set.range (fun t : ℝ => |cdf (laws n : Measure ℝ) t - cdf (law : Measure ℝ) t|)))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform_error_of_continuous_cdf hF h (ε := ε/2) (by positivity)] with n hn
  let E (t : ℝ) := |cdf (laws n : Measure ℝ) t - cdf (law : Measure ℝ) t|
  have hAll : ∀ x ∈ Set.range E, x ≤ ε/2 := by
    intro x hx
    obtain ⟨t, ht⟩ := hx
    rw [← ht]
    exact (hn t).le
  have hB : BddAbove (Set.range E) := ⟨ε/2,hAll⟩
  have hS : sSup (Set.range E) ≤ ε/2 := csSup_le (range_nonempty _) hAll
  have hN : 0 ≤ sSup (Set.range E) := (abs_nonneg _).trans (le_csSup hB ⟨(0 : ℝ),rfl⟩)
  change dist (sSup (Set.range E)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hN]
  linarith

/-- In the deterministic calibration example the discontinuous limit leaves uniform error one. -/
theorem positiveConstantReadings_sup_error (n : ℕ) :
    sSup (range (fun t : ℝ => |cdf (Measure.dirac (1 / ((n : ℝ) + 1))) t - cdf (Measure.dirac 0) t|)) = 1 := by
  let E (t : ℝ) := |cdf (Measure.dirac (1 / ((n : ℝ) + 1))) t - cdf (Measure.dirac 0) t|
  have hUpper : ∀ x ∈ range E, x ≤ 1 := by
    rintro x ⟨t, rfl⟩
    dsimp only [E]
    rw [abs_le]
    have hReadingLow := cdf_nonneg (Measure.dirac (1 / ((n : ℝ) + 1))) t
    have hReadingHigh := cdf_le_one (Measure.dirac (1 / ((n : ℝ) + 1))) t
    have hTruthLow := cdf_nonneg (Measure.dirac 0) t
    have hTruthHigh := cdf_le_one (Measure.dirac 0) t
    exact ⟨by linarith, by linarith⟩
  have hAtZero : E 0 = 1 := by
    have hReading := positiveConstantReadings_cdf.2.1 n
    have hTruth := positiveConstantReadings_cdf.2.2
    change cdf (Measure.dirac (1 / ((n : ℝ) + 1))) 0 = 0 at hReading
    change cdf (Measure.dirac (0 : ℝ)) 0 = 1 at hTruth
    dsimp only [E]
    rw [hReading, hTruth]
    norm_num
  change sSup (range E) = 1
  exact le_antisymm (csSup_le (range_nonempty _) hUpper) (le_csSup ⟨1, hUpper⟩ ⟨0, hAtZero⟩)

end MathLibrary.Probability.WeakConvergence
