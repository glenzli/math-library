import MathLibrary.GeometricMeasureTheory.AlmostEverywhereBallGrowth.UniformClosedBallGrowth
import MathLibrary.GeometricMeasureTheory.BallMass.BallMassDistribution

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set Metric
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Restricting the measure to the Borel set of eligible centers gives a
global bound. The two constants cover radii below and above 1/(2m).

Math Workspace anchor: h-5379f3a980912830
-/
theorem closedBallGrowth_restrict_rationalBallGrowthSet (μ : Measure X) [IsFiniteMeasure μ]
    {E : Set X} (hE : MeasurableSet E) {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 0 < m) :
    let F := rationalBallGrowthSet μ E s m
    let ν := μ.restrict F
    let C := max ((m : ℝ)*(2 : ℝ)^s) ((ν univ).toReal * (2*(m : ℝ))^s)
    0 < C ∧ ∀ y r, 0 < r → ν (closedBall y r) ≤ ENNReal.ofReal (C*r^s) := by
  let F := rationalBallGrowthSet μ E s m
  let ν := μ.restrict F
  let C₀ := (m : ℝ)*(2 : ℝ)^s
  let C₁ := (ν univ).toReal * (2*(m : ℝ))^s
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hTwo : 0 < 2*(m : ℝ) := by positivity
  have hF := measurableSet_rationalBallGrowthSet μ hE s m
  change 0 < max C₀ C₁ ∧ ∀ y r, 0 < r →
    ν (closedBall y r) ≤ ENNReal.ofReal (max C₀ C₁*r^s)
  have hC₀ : 0 < C₀ := mul_pos hmR (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨hC₀.trans_le (le_max_left _ _),?_⟩
  intro y r hr
  have hPowerNonneg : 0 ≤ r^s := Real.rpow_nonneg hr.le s
  by_cases hSmall : r < 1/(2*(m : ℝ))
  · rcases (closedBall y r ∩ F).eq_empty_or_nonempty with hEmpty | ⟨x,hx,hxF⟩
    · change (μ.restrict F) (closedBall y r) ≤ _
      rw [Measure.restrict_apply' hF,hEmpty,measure_empty]
      exact zero_le _
    have hCutoff : 2*r < 1/(m : ℝ) := by
      apply (lt_div_iff₀ hmR).2
      have h := (lt_div_iff₀ hTwo).1 hSmall
      nlinarith only [h]
    have hSubset : closedBall y r ⊆ closedBall x (2*r) := by
      apply closedBall_subset_closedBall'
      have hDist : dist y x ≤ r := by
        rw [dist_comm]
        exact mem_closedBall.1 hx
      linarith only [hDist]
    calc
      ν (closedBall y r) ≤ μ (closedBall y r) := Measure.restrict_le_self _
      _ ≤ μ (closedBall x (2*r)) := measure_mono hSubset
      _ ≤ ENNReal.ofReal ((m : ℝ)*(2*r)^s) :=
        rationalBallGrowthSet_closedBall_bound μ hs.le hxF (by positivity) hCutoff
      _ = ENNReal.ofReal (C₀*r^s) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le, ← mul_assoc]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hPowerNonneg)
  · have hScale : 1 ≤ (2*(m : ℝ))*r := by
      simpa only [mul_comm] using (div_le_iff₀ hTwo).1 (le_of_not_gt hSmall)
    have hPower : 1 ≤ ((2*(m : ℝ))*r)^s := Real.one_le_rpow hScale hs.le
    calc
      ν (closedBall y r) ≤ ν univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (ν univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
      _ ≤ ENNReal.ofReal ((ν univ).toReal*((2*(m : ℝ))*r)^s) :=
        ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right ENNReal.toReal_nonneg hPower)
      _ = ENNReal.ofReal (C₁*r^s) := by rw [Real.mul_rpow hTwo.le hr.le, ← mul_assoc]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hPowerNonneg)

/-- An almost-everywhere local closed-ball growth bound with exponent s
forces the original Borel set to have Hausdorff dimension at least s.

Math Workspace anchor: h-5379f3a980912830
-/
theorem dimH_ge_of_ae_local_closedBallGrowth (μ : Measure X) [IsFiniteMeasure μ]
    {E : Set X} (hE : MeasurableSet E) (hSupport : μ Eᶜ = 0) (hμ : μ ≠ 0)
    {s : ℝ} (hs : 0 < s)
    (hLocal : ∀ᵐ x ∂μ, x ∈ E → ∃ A > 0, ∃ r₀ > 0,
      ∀ r, 0 < r → r < r₀ → μ (closedBall x r) ≤ ENNReal.ofReal (A*r^s)) :
    ENNReal.ofReal s ≤ dimH E := by
  obtain ⟨m, hm, hMass⟩ := exists_positive_rationalBallGrowthSet μ hE hSupport hμ hLocal
  let F := rationalBallGrowthSet μ E s m
  let ν := μ.restrict F
  have hF := measurableSet_rationalBallGrowthSet μ hE s m
  have hSub : F ⊆ E := fun _ hx => hx.1
  have hν : ν ≠ 0 := by
    apply Measure.measure_univ_ne_zero.1
    change (μ.restrict F) univ ≠ 0
    rw [Measure.restrict_apply_univ]
    exact hMass.ne'
  have hνSupport : ν Eᶜ = 0 := by
    have hEmpty : Eᶜ ∩ F = ∅ :=
      eq_empty_iff_forall_notMem.2 (fun x hx => hx.1 (hSub hx.2))
    change (μ.restrict F) Eᶜ = 0
    rw [Measure.restrict_apply' hF,hEmpty,measure_empty]
  obtain ⟨hC,hBall⟩ := closedBallGrowth_restrict_rationalBallGrowthSet μ hE hs hm
  exact (ball_mass_distribution_content_measure_and_dim ν hE hνSupport hν hC hs hBall).2.2

end MathLibrary.GeometricMeasureTheory
