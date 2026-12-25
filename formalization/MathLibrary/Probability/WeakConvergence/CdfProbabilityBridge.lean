import MathLibrary.Probability.WeakConvergence.CdfLimits
import MathLibrary.Probability.WeakLaw.SampleMean

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace MathLibrary.Probability.WeakConvergence

open MathLibrary.Probability.ContinuousDistributions

/-- Moving the threshold in each direction isolates the same large-error event. -/
theorem cdf_threshold_sandwich {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (t ε : ℝ) :
    let E := {ω | ε < |X ω - Y ω|}
    cdf (μ.map Y) (t - ε) - μ.real E ≤ cdf (μ.map X) t ∧
      cdf (μ.map X) t ≤ cdf (μ.map Y) (t + ε) + μ.real E := by
  letI : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  letI : IsProbabilityMeasure (μ.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  let A := {ω | Y ω ≤ t - ε}
  let B := {ω | X ω ≤ t}
  let C := {ω | Y ω ≤ t + ε}
  let E := {ω | ε < |X ω - Y ω|}
  have hL : A ⊆ B ∪ E := by
    intro ω (h : Y ω ≤ t - ε)
    by_cases hE : ω ∈ E
    · exact Or.inr hE
    · have hDiff : |X ω - Y ω| ≤ ε := le_of_not_gt hE
      exact Or.inl (by change X ω ≤ t; linarith [(abs_le.mp hDiff).2])
  have hR : B ⊆ C ∪ E := by
    intro ω (h : X ω ≤ t)
    by_cases hE : ω ∈ E
    · exact Or.inr hE
    · have hDiff : |X ω - Y ω| ≤ ε := le_of_not_gt hE
      exact Or.inl (by change Y ω ≤ t + ε; linarith [(abs_le.mp hDiff).1])
  change cdf (μ.map Y) (t-ε) - μ.real E ≤ cdf (μ.map X) t ∧
    cdf (μ.map X) t ≤ cdf (μ.map Y) (t+ε) + μ.real E
  simp only [cdf_eq_real, map_measureReal_apply hX measurableSet_Iic, map_measureReal_apply hY measurableSet_Iic]
  change μ.real A - μ.real E ≤ μ.real B ∧ μ.real B ≤ μ.real C + μ.real E
  have hLeft := (measureReal_mono hL).trans (measureReal_union_le (μ := μ) B E)
  have hRight := (measureReal_mono hR).trans (measureReal_union_le (μ := μ) C E)
  exact ⟨by linarith, hRight⟩

/-- Convergence at the continuum of non-atomic thresholds suffices for convergence in
probability to a deterministic constant. -/
theorem tendstoInMeasure_const_of_cdfConverges {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (c : ℝ)
    (h : CdfConverges (fun n => ⟨μ.map (X n), Measure.isProbabilityMeasure_map ((hX n).aemeasurable)⟩)
      atTop ⟨Measure.dirac c, inferInstance⟩) :
    TendstoInMeasure μ X atTop (fun _ => c) := by
  rw [MathLibrary.Probability.WeakLaw.tendstoInMeasure_iff_real_strict_tail μ]
  intro ε hε
  let a := c - ε
  let b := c + ε
  have ha : a < c := by dsimp [a]; linarith
  have hb : c < b := by dsimp [b]; linarith
  have hMass (t : ℝ) (ht : c ≠ t) : ContinuousAt (cdf (Measure.dirac c)) t := by
    apply (cdf_continuousAt_iff_no_point_mass _ _).mpr
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem (by simpa using ht)]
  have hA := h a (hMass a ha.ne.symm)
  have hB := h b (hMass b hb.ne)
  change Tendsto (fun n => cdf (μ.map (X n)) a) atTop (𝓝 (cdf (Measure.dirac c) a)) at hA
  change Tendsto (fun n => cdf (μ.map (X n)) b) atTop (𝓝 (cdf (Measure.dirac c) b)) at hB
  rw [deterministicTime_cdf, if_neg (not_le.mpr ha)] at hA
  rw [deterministicTime_cdf, if_pos hb.le] at hB
  have hp (n : ℕ) : IsProbabilityMeasure (μ.map (X n)) := Measure.isProbabilityMeasure_map (hX n).aemeasurable
  simp only [cdf_eq_real, map_measureReal_apply (hX _) measurableSet_Iic] at hA hB
  let A (n : ℕ) := {ω | X n ω ≤ a}
  let B (n : ℕ) := {ω | X n ω ≤ b}
  have hV : Tendsto (fun n => μ.real (A n) + μ.real (B n)ᶜ) atTop (𝓝 0) := by
    have hOne : Tendsto (fun n => 1 - μ.real (B n)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub hB
    have hC n : μ.real (B n)ᶜ = 1 - μ.real (B n) := by
      have hMeas : MeasurableSet (B n) := (hX n) measurableSet_Iic
      rw [measureReal_compl hMeas, probReal_univ]
    simp_rw [hC]
    simpa only [add_zero] using hA.add hOne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hV (fun _ => measureReal_nonneg) ?_
  intro n
  have hs : {ω | ε < |X n ω - c|} ⊆ A n ∪ (B n)ᶜ := by
    intro ω (hw : ε < |X n ω - c|)
    by_cases hu : X n ω ≤ a
    · exact Or.inl hu
    · right
      intro hv
      have hv' : X n ω ≤ b := hv
      have hd : |X n ω - c| ≤ ε := by
        rw [abs_le]
        dsimp [a,b] at hu hv'
        exact ⟨by linarith [lt_of_not_ge hu], by linarith⟩
      exact (not_lt_of_ge hd) hw
  exact (measureReal_mono hs).trans (measureReal_union_le _ _)

end MathLibrary.Probability.WeakConvergence
