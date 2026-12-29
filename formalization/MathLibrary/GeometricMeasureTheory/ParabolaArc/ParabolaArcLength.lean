import MathLibrary.GeometricMeasureTheory.ParabolaArc.ParabolaArcIntegral

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

noncomputable section

private def gridTime (n i : ℕ) : ℝ := (i : ℝ) / (n : ℝ)

private theorem grid_nonneg (n i : ℕ) : 0 ≤ gridTime n i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem grid_mono (n : ℕ) : Monotone (gridTime n) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg n)

private theorem grid_zero (n : ℕ) : gridTime n 0 = 0 := by simp [gridTime]

private theorem grid_self {n : ℕ} (hn : 0 < n) : gridTime n n = 1 :=
  div_self (by exact_mod_cast hn.ne')

private theorem grid_step (n i : ℕ) : gridTime n (i+1) - gridTime n i = 1/(n : ℝ) := by
  simp only [gridTime, Nat.cast_add, Nat.cast_one]
  ring

private theorem grid_cover {n : ℕ} (hn : 0 < n) :
    (⋃ i ∈ Finset.range n, Icc (gridTime n i) (gridTime n (i+1))) = Icc 0 1 := by
  have H (m : ℕ) (hm : 0 < m) :
      (⋃ i < m, Icc (gridTime n i) (gridTime n (i+1))) = Icc 0 (gridTime n m) := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [biUnion_lt_succ]
      by_cases h : m = 0
      · simp [h, grid_zero]
      · rw [ih (Nat.pos_of_ne_zero h), Icc_union_Icc_eq_Icc (grid_nonneg n m) (grid_mono n m.le_succ)]
  simpa only [Finset.mem_range, grid_self hn] using H n hn

private theorem parabola_grid_measure_sum {n : ℕ} (hn : 0 < n) :
    μH[1] (parabola '' Icc 0 1) =
      ∑ i ∈ Finset.range n, μH[1] (parabola '' Icc (gridTime n i) (gridTime n (i+1))) := by
  letI : NoAtoms (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) :=
    Measure.noAtoms_hausdorff _ zero_lt_one
  let P i := parabola '' Icc (gridTime n i) (gridTime n (i+1))
  have hcover : parabola '' Icc 0 1 = ⋃ i ∈ Finset.range n, P i := by
    rw [← grid_cover hn]
    simp only [P, image_iUnion]
  have hsep {i j : ℕ} (hij : i < j) : (P i ∩ P j).Subsingleton := by
    dsimp only [P]
    rw [← image_inter parabola_injective]
    apply Set.Subsingleton.image
    intro x hx y hy
    have h := grid_mono n (Nat.succ_le_of_lt hij)
    exact le_antisymm (hx.1.2.trans (h.trans hy.2.1)) (hy.1.2.trans (h.trans hx.2.1))
  rw [hcover]
  apply measure_biUnion_finset₀
  · intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hsep h).measure_zero _
    · change μH[1] (P i ∩ P j) = 0
      rw [inter_comm]
      exact (hsep h).measure_zero _
  · intro i _
    exact (isCompact_Icc.image continuous_parabola).isClosed.measurableSet.nullMeasurableSet

private def lowerSum (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, parabolaSpeed (gridTime n i) * (1/(n : ℝ))

private def upperSum (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, parabolaSpeed (gridTime n (i+1)) * (1/(n : ℝ))

private theorem measure_bounds {n : ℕ} (hn : 0 < n) :
    lowerSum n ≤ (μH[1] (parabola '' Icc 0 1)).toReal ∧
      (μH[1] (parabola '' Icc 0 1)).toReal ≤ upperSum n := by
  have hfinite (i : ℕ) : μH[1] (parabola '' Icc (gridTime n i) (gridTime n (i+1))) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hausdorffMeasure_parabola_subinterval_bounds (grid_nonneg n i)).2
  rw [parabola_grid_measure_sum hn, ENNReal.toReal_sum (fun i _ => hfinite i)]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    have h := ENNReal.toReal_mono (hfinite i)
      (hausdorffMeasure_parabola_subinterval_bounds (grid_nonneg n i)).1
    rw [ENNReal.toReal_ofReal
      (mul_nonneg (parabolaSpeed_pos _).le (sub_nonneg.mpr (grid_mono n i.le_succ))), grid_step] at h
    exact h
  · refine Finset.sum_le_sum fun i _ => ?_
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hausdorffMeasure_parabola_subinterval_bounds (b := gridTime n (i+1)) (grid_nonneg n i)).2
    rw [ENNReal.toReal_ofReal
      (mul_nonneg (parabolaSpeed_pos _).le (sub_nonneg.mpr (grid_mono n i.le_succ))), grid_step] at h
    exact h

private theorem integral_bounds {n : ℕ} (hn : 0 < n) :
    lowerSum n ≤ (∫ t in (0 : ℝ)..1, parabolaSpeed t) ∧
      (∫ t in (0 : ℝ)..1, parabolaSpeed t) ≤ upperSum n := by
  have hSum : (∑ i ∈ Finset.range n, ∫ t in gridTime n i..gridTime n (i+1), parabolaSpeed t) =
      (∫ t in (0 : ℝ)..1, parabolaSpeed t) := by
    simpa only [grid_zero, grid_self hn] using
      (intervalIntegral.sum_integral_adjacent_intervals (a := gridTime n) (n := n) (μ := volume)
        (f := parabolaSpeed) fun _ _ => continuous_parabolaSpeed.intervalIntegrable _ _)
  rw [← hSum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    have h := intervalIntegral.integral_mono_on (μ := volume) (grid_mono n i.le_succ)
      (intervalIntegrable_const (c := parabolaSpeed (gridTime n i)))
      (continuous_parabolaSpeed.intervalIntegrable _ _) fun _ ht =>
        parabolaSpeed_monotoneOn (grid_nonneg n i) ((grid_nonneg n i).trans ht.1) ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul, grid_step, mul_comm] at h
    exact h
  · refine Finset.sum_le_sum fun i _ => ?_
    have h := intervalIntegral.integral_mono_on (μ := volume) (grid_mono n i.le_succ)
      (continuous_parabolaSpeed.intervalIntegrable _ _)
      (intervalIntegrable_const (c := parabolaSpeed (gridTime n (i+1)))) fun _ ht =>
        parabolaSpeed_monotoneOn ((grid_nonneg n i).trans ht.1) (grid_nonneg n (i+1)) ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul, grid_step, mul_comm] at h
    exact h

private theorem sums_difference {n : ℕ} (hn : 0 < n) :
    upperSum n - lowerSum n = (parabolaSpeed 1 - parabolaSpeed 0) / (n : ℝ) := by
  unfold upperSum lowerSum
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [← Finset.sum_mul, Finset.sum_range_sub (fun i => parabolaSpeed (gridTime n i)), grid_self hn, grid_zero]
  ring

/-- The unnormalized one-dimensional Hausdorff measure of the actual unit
parabola arc equals the integral of its actual speed.

Math Workspace anchor: h-32631a7bbb3306e5
-/
theorem hausdorffMeasure_parabola_unit_eq_integral :
    μH[1] (parabola '' Icc 0 1) = ENNReal.ofReal (∫ t in (0 : ℝ)..1, parabolaSpeed t) := by
  have hfinite : μH[1] (parabola '' Icc 0 1) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hausdorffMeasure_parabola_subinterval_bounds le_rfl).2
  suffices h : (μH[1] (parabola '' Icc 0 1)).toReal = ∫ t in (0 : ℝ)..1, parabolaSpeed t by
    rw [← h, ENNReal.ofReal_toReal hfinite]
  by_contra hne
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε := |(μH[1] (parabola '' Icc 0 1)).toReal - ∫ t in (0 : ℝ)..1, parabolaSpeed t| / 2
  have hε : 0 < ε := half_pos hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((parabolaSpeed 1 - parabolaSpeed 0) / ε))
  have hnR : 0 < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hnN : 0 < n := by exact_mod_cast hnR
  have hsmall : (parabolaSpeed 1 - parabolaSpeed 0) / (n : ℝ) < ε := by
    have h := (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hn)
    exact (div_lt_iff₀ hnR).2 (by simpa only [mul_comm] using h)
  have hgap := sums_difference hnN
  obtain ⟨hML, hMU⟩ := measure_bounds hnN
  obtain ⟨hIL, hIU⟩ := integral_bounds hnN
  have habs : |(μH[1] (parabola '' Icc 0 1)).toReal - ∫ t in (0 : ℝ)..1, parabolaSpeed t| ≤ ε :=
    abs_le.2 ⟨by linarith only [hML, hIU, hgap, hsmall], by linarith only [hMU, hIL, hgap, hsmall]⟩
  exact (not_le.mpr (half_lt_self hpos)) habs

/-- The exact Hausdorff length of the unit-parameter parabola arc.

Math Workspace anchor: h-32631a7bbb3306e5
-/
theorem hausdorffMeasure_parabola_unit :
    μH[1] (parabola '' Icc 0 1) =
      ENNReal.ofReal (Real.sqrt 5 / 2 + Real.log (2 + Real.sqrt 5) / 4) := by
  rw [hausdorffMeasure_parabola_unit_eq_integral, integral_parabolaSpeed_unit]

end

end MathLibrary.GeometricMeasureTheory
