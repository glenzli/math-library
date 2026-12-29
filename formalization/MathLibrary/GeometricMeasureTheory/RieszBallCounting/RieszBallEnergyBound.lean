import MathLibrary.GeometricMeasureTheory.RieszBallCounting.RieszBallCounting

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- Integrating the small-radius growth bound and the large-radius total-mass bound
preserves the exact two summands in the Riesz energy estimate.

Math Workspace anchor: h-cbe95b308a56d4e1
-/
theorem rieszEnergy_le_of_closedBall_growth {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ] {t s A : ℝ} (ht : 0 < t) (hst : t < s)
    (hBall : ∀ (x : X) (r : ℝ), 0 < r → r ≤ 1 → μ (closedBall x r) ≤ ENNReal.ofReal (A*r^s)) :
    rieszEnergy μ t ≤ ENNReal.ofReal t * ENNReal.ofReal A * μ univ / ENNReal.ofReal (s-t) + (μ univ)^2 := by
  let M := μ univ
  let f (r : ℝ) := rieszRadialWeight t r * rieszClosedBallCount μ r
  have hSmall (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      f r ≤ ENNReal.ofReal A * M * ENNReal.ofReal r ^ (s-t-1) := by
    have hCount : rieszClosedBallCount μ r ≤ ENNReal.ofReal (A*r^s) * M := by
      calc
        _ ≤ ∫⁻ _ : X, ENNReal.ofReal (A*r^s) ∂μ := lintegral_mono fun x => hBall x r hr.1 hr.2
        _ = _ := lintegral_const _
    calc
      f r ≤ rieszRadialWeight t r * (ENNReal.ofReal (A*r^s) * M) :=
        mul_le_mul_of_nonneg_left hCount (zero_le _)
      _ = _ := by
        rw [rieszRadialWeight, ENNReal.ofReal_mul' (Real.rpow_nonneg hr.1.le _),
          ← ENNReal.ofReal_rpow_of_pos hr.1]
        calc
          _ = ENNReal.ofReal A * M * (ENNReal.ofReal r ^ (-t-1) * ENNReal.ofReal r ^ s) := by ac_rfl
          _ = _ := by
            rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hr.1).ne' ENNReal.ofReal_ne_top,
              show -t-1+s = s-t-1 by ring]
  have hLarge (r : ℝ) : f r ≤ M^2 * rieszRadialWeight t r := by
    have hCount : rieszClosedBallCount μ r ≤ M * M := by
      calc
        _ ≤ ∫⁻ _ : X, M ∂μ := lintegral_mono fun _ => measure_mono (subset_univ _)
        _ = _ := lintegral_const _
    exact (mul_le_mul_of_nonneg_left hCount (zero_le _)).trans (by rw [pow_two, mul_comm])
  have hSmallInt : (∫⁻ r in Ioc (0 : ℝ) 1, f r) ≤ ENNReal.ofReal A * M / ENNReal.ofReal (s-t) := by
    calc
      _ ≤ ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal A * M * ENNReal.ofReal r ^ (s-t-1) :=
        setLIntegral_mono' measurableSet_Ioc hSmall
      _ = _ := by
        have hm : Measurable fun r : ℝ => ENNReal.ofReal r ^ (s-t-1) :=
          ENNReal.continuous_rpow_const.measurable.comp ENNReal.continuous_ofReal.measurable
        rw [lintegral_const_mul _ hm, lintegral_ennreal_rpow_Ioc_zero_one (by linarith only [hst]),
          show s-t-1+1 = s-t by ring, ENNReal.ofReal_div_of_pos (sub_pos.mpr hst),
          ENNReal.ofReal_one, one_div, div_eq_mul_inv]
  have hLargeInt : (∫⁻ r in Ioi (1 : ℝ), f r) ≤ M^2 / ENNReal.ofReal t := by
    calc
      _ ≤ ∫⁻ r in Ioi (1 : ℝ), M^2 * rieszRadialWeight t r :=
        setLIntegral_mono' measurableSet_Ioi fun r _ => hLarge r
      _ = _ := by
        have hm : Measurable (rieszRadialWeight t) :=
          ENNReal.continuous_rpow_const.measurable.comp ENNReal.continuous_ofReal.measurable
        rw [lintegral_const_mul _ hm, rieszRadialWeight_lintegral_Ioi ht zero_lt_one,
          ENNReal.ofReal_one, ENNReal.one_rpow, one_div, div_eq_mul_inv]
  have hCover : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext r
    constructor
    · intro hr
      rcases le_or_gt r 1 with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact h.1
      · exact (show (0 : ℝ) < 1 from zero_lt_one).trans (show (1 : ℝ) < r from h)
  have hDisjoint : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := disjoint_left.2 fun _ ha hb => hb.not_ge ha.2
  have hSplit : (∫⁻ r in Ioi (0 : ℝ), f r) = (∫⁻ r in Ioc (0 : ℝ) 1, f r) + ∫⁻ r in Ioi (1 : ℝ), f r := by
    rw [hCover, lintegral_union measurableSet_Ioi hDisjoint]
  rw [rieszEnergy_eq_closedBall_lintegral μ ht]
  change ENNReal.ofReal t * (∫⁻ r in Ioi (0 : ℝ), f r) ≤
    ENNReal.ofReal t * ENNReal.ofReal A * M / ENNReal.ofReal (s-t) + M^2
  rw [hSplit]
  calc
    _ ≤ ENNReal.ofReal t * (ENNReal.ofReal A * M / ENNReal.ofReal (s-t) + M^2 / ENNReal.ofReal t) :=
      mul_le_mul_of_nonneg_left (add_le_add hSmallInt hLargeInt) (zero_le _)
    _ = _ := by
      rw [mul_add]
      congr 1
      · simp only [div_eq_mul_inv]
        ac_rfl
      · rw [div_eq_mul_inv, mul_comm (M^2) _,
          ENNReal.mul_inv_cancel_left (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top]

end MathLibrary.GeometricMeasureTheory
