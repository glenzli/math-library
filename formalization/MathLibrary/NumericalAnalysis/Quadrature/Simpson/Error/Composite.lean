import MathLibrary.NumericalAnalysis.Quadrature.Simpson.Composite.Refinement
import MathLibrary.NumericalAnalysis.Quadrature.Simpson.Remainder.SinglePanel
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-! # Composite Simpson remainder, exactness, and the quartic benchmark -/

open Finset MeasureTheory Polynomial Set intervalIntegral

namespace MathLibrary.NumericalAnalysis.Quadrature.Simpson

noncomputable section

/-- Math Workspace anchor: h-3a1ca08b65cf139f
The signed composite error is the integral minus the composite quadrature value. -/
def simpsonCompositeError (f : ℝ → ℝ) (m : ℕ) (a b : ℝ) : ℝ :=
  (∫ x in a..b, f x) - simpsonComposite f m a b

private theorem smallStep_positive {a b : ℝ} {m : ℕ} (ordered : a < b) (positive : 0 < m) :
    0 < smallStep a b m := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast positive
  exact div_pos (sub_pos.mpr ordered) (by positivity)

private def panelPoint (a b : ℝ) (m i : ℕ) : ℝ := gridPoint a (smallStep a b m) (2 * i)

private theorem panelPoint_zero (a b : ℝ) (m : ℕ) : panelPoint a b m 0 = a := by
  simp [panelPoint]

private theorem panelPoint_last {a b : ℝ} {m : ℕ} (positive : 0 < m) : panelPoint a b m m = b :=
  gridPoint_last positive

private theorem panelPoint_increasing {a b : ℝ} {m : ℕ} (ordered : a < b) (positive : 0 < m) :
    StrictMono (panelPoint a b m) := by
  intro i j hij
  have cast : (↑(2 * i) : ℝ) < (↑(2 * j) : ℝ) := by
    exact_mod_cast Nat.mul_lt_mul_of_pos_left hij (by decide : 0 < 2)
  unfold panelPoint gridPoint
  linarith [mul_lt_mul_of_pos_right cast (smallStep_positive ordered positive)]

private theorem panelPoint_halfWidth (a b : ℝ) (m i : ℕ) :
    panelHalfWidth (panelPoint a b m i) (panelPoint a b m (i + 1)) = smallStep a b m := by
  simp only [panelPoint, panelHalfWidth, gridPoint, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one]
  ring

private theorem C4OnInterval.restrict {f d₁ d₂ d₃ d₄ : ℝ → ℝ} {a b c d : ℝ}
    (smooth : C4OnInterval f d₁ d₂ d₃ d₄ a b) (left : a ≤ c) (right : d ≤ b) :
    C4OnInterval f d₁ d₂ d₃ d₄ c d where
  continuous_f := smooth.continuous_f.mono (Icc_subset_Icc left right)
  continuous_first := smooth.continuous_first.mono (Icc_subset_Icc left right)
  continuous_second := smooth.continuous_second.mono (Icc_subset_Icc left right)
  continuous_third := smooth.continuous_third.mono (Icc_subset_Icc left right)
  continuous_fourth := smooth.continuous_fourth.mono (Icc_subset_Icc left right)
  deriv_f := fun x hx => smooth.deriv_f x ⟨left.trans_lt hx.1, hx.2.trans_le right⟩
  deriv_first := fun x hx => smooth.deriv_first x ⟨left.trans_lt hx.1, hx.2.trans_le right⟩
  deriv_second := fun x hx => smooth.deriv_second x ⟨left.trans_lt hx.1, hx.2.trans_le right⟩
  deriv_third := fun x hx => smooth.deriv_third x ⟨left.trans_lt hx.1, hx.2.trans_le right⟩

private theorem composite_error_sum {f : ℝ → ℝ} {a b : ℝ} {m : ℕ} (ordered : a < b)
    (positive : 0 < m) (continuous : ContinuousOn f (Icc a b)) :
    simpsonCompositeError f m a b = ∑ i ∈ range m,
      simpsonError f (panelPoint a b m i) (panelPoint a b m (i + 1)) := by
  have mono := (panelPoint_increasing ordered positive).monotone
  have integrable : ∀ i < m, IntervalIntegrable f volume (panelPoint a b m i)
      (panelPoint a b m (i + 1)) := by
    intro i hi
    have left := mono (Nat.zero_le i)
    have right := mono (Nat.succ_le_of_lt hi)
    rw [panelPoint_zero] at left
    rw [panelPoint_last positive] at right
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (mono (Nat.le_succ i))]
    exact continuous.mono (Icc_subset_Icc left right)
  have integral_sum := sum_integral_adjacent_intervals integrable
  rw [panelPoint_zero, panelPoint_last positive] at integral_sum
  change (∫ x in a..b, f x) - (∑ i ∈ range m,
    simpsonPanel f (panelPoint a b m i) (panelPoint a b m (i + 1))) = _
  rw [← integral_sum, ← sum_sub_distrib]
  rfl

private theorem finite_mean_value {g : ℝ → ℝ} {a b : ℝ} {m : ℕ} (positive : 0 < m)
    (continuous : ContinuousOn g (Ioo a b)) (sample : ℕ → ℝ)
    (interior : ∀ i ∈ range m, sample i ∈ Ioo a b) :
    ∃ ξ ∈ Ioo a b, (m : ℝ) * g ξ = ∑ i ∈ range m, g (sample i) := by
  have nonempty : (range m).Nonempty := nonempty_range_iff.mpr (Nat.ne_of_gt positive)
  let values := fun i => g (sample i)
  obtain ⟨lo, lo_mem, lower⟩ := exists_min_image (range m) values nonempty
  obtain ⟨hi, hi_mem, upper⟩ := exists_max_image (range m) values nonempty
  let total := ∑ i ∈ range m, values i
  have hm : (0 : ℝ) < m := by exact_mod_cast positive
  have lower_sum : (m : ℝ) * values lo ≤ total := by
    simpa only [sum_const, card_range, nsmul_eq_mul, total] using sum_le_sum lower
  have upper_sum : total ≤ (m : ℝ) * values hi := by
    simpa only [sum_const, card_range, nsmul_eq_mul, total] using sum_le_sum upper
  have average : total / (m : ℝ) ∈ Icc (g (sample lo)) (g (sample hi)) :=
    ⟨(le_div_iff₀ hm).2 (by simpa only [mul_comm] using lower_sum),
      (div_le_iff₀ hm).2 (by simpa only [mul_comm] using upper_sum)⟩
  obtain ⟨ξ, hx, measured⟩ := isPreconnected_Ioo.intermediate_value
    (interior lo lo_mem) (interior hi hi_mem) continuous average
  refine ⟨ξ, hx, ?_⟩
  rw [mul_comm, measured, div_mul_cancel₀ _ (ne_of_gt hm)]

/-- Math Workspace anchor: h-3a1ca08b65cf139f
The composite signed error is given by the fourth derivative at one interior point. -/
theorem simpsonComposite_remainder {f d₁ d₂ d₃ d₄ : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (ordered : a < b) (positive : 0 < m) (smooth : C4OnInterval f d₁ d₂ d₃ d₄ a b) :
    ∃ ξ ∈ Ioo a b, simpsonCompositeError f m a b =
      -(b - a) * (smallStep a b m) ^ 4 / 180 * d₄ ξ := by
  let h := smallStep a b m
  let x := panelPoint a b m
  have increasing := panelPoint_increasing ordered positive
  have mono := increasing.monotone
  have local_remainder (i : ℕ) (hi : i < m) :
      ∃ ξ ∈ Ioo a b, simpsonError f (x i) (x (i + 1)) = -h ^ 5 / 90 * d₄ ξ := by
    have left : a ≤ x i := by
      simpa only [x, panelPoint_zero] using mono (Nat.zero_le i)
    have right : x (i + 1) ≤ b := by
      simpa only [x, panelPoint_last positive] using mono (Nat.succ_le_of_lt hi)
    obtain ⟨ξ, hξ, remainder, _⟩ := simpsonPanel_remainder (increasing (Nat.lt_succ_self i))
      (smooth.restrict left right)
    refine ⟨ξ, ⟨left.trans_lt hξ.1, hξ.2.trans_le right⟩, ?_⟩
    simpa only [x, panelPoint_halfWidth] using remainder
  choose ξ inside remainder using local_remainder
  let sample := fun i => if hi : i < m then ξ i hi else a
  have sample_interior : ∀ i ∈ range m, sample i ∈ Ioo a b := by
    intro i hi
    have hit := mem_range.mp hi
    simpa only [sample, dif_pos hit] using inside i hit
  obtain ⟨z, hz, weighted_mean⟩ := finite_mean_value positive
    (smooth.continuous_fourth.mono Ioo_subset_Icc_self) sample sample_interior
  have mesh_length : (m : ℝ) * h = (b - a) / 2 := by
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt positive)
    dsimp [h, smallStep]
    field_simp
  refine ⟨z, hz, ?_⟩
  calc
    simpsonCompositeError f m a b = ∑ i ∈ range m, simpsonError f (x i) (x (i + 1)) :=
      composite_error_sum ordered positive smooth.continuous_f
    _ = ∑ i ∈ range m, -h ^ 5 / 90 * d₄ (sample i) := by
      apply sum_congr rfl
      intro i hi
      have hit := mem_range.mp hi
      simpa only [sample, dif_pos hit] using remainder i hit
    _ = (-h ^ 5 / 90) * ((m : ℝ) * d₄ z) := by rw [← mul_sum, ← weighted_mean]
    _ = (-h ^ 4 / 90) * ((m : ℝ) * h) * d₄ z := by ring
    _ = -(b - a) * h ^ 4 / 180 * d₄ z := by rw [mesh_length]; ring

/-- Math Workspace anchor: h-3a1ca08b65cf139f
The fourth-derivative bound uses the attained maximum over the closed interval. -/
theorem simpsonComposite_max_error {f d₁ d₂ d₃ d₄ : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (ordered : a < b) (positive : 0 < m) (smooth : C4OnInterval f d₁ d₂ d₃ d₄ a b) :
    ∃ y ∈ Icc a b, (∀ x ∈ Icc a b, |d₄ x| ≤ |d₄ y|) ∧
      |simpsonCompositeError f m a b| ≤ (b - a) * (smallStep a b m) ^ 4 / 180 * |d₄ y| := by
  obtain ⟨ξ, inside, value⟩ := simpsonComposite_remainder ordered positive smooth
  obtain ⟨y, hy, maximum⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ordered.le)
    smooth.continuous_fourth.abs
  have width := sub_pos.mpr ordered
  let coefficient := (b - a) * (smallStep a b m) ^ 4 / 180
  have coefficient_nonneg : 0 ≤ coefficient := by dsimp [coefficient]; positivity
  have abs_error : |simpsonCompositeError f m a b| = coefficient * |d₄ ξ| := by
    rw [value]
    have signed : -(b - a) * (smallStep a b m) ^ 4 / 180 * d₄ ξ = -(coefficient * d₄ ξ) := by
      dsimp only [coefficient]
      ring
    rw [signed, abs_neg, abs_mul, abs_of_nonneg coefficient_nonneg]
  refine ⟨y, hy, isMaxOn_iff.mp maximum, ?_⟩
  rw [abs_error]
  exact mul_le_mul_of_nonneg_left ((isMaxOn_iff.mp maximum) ξ (Ioo_subset_Icc_self inside))
    coefficient_nonneg

private theorem shifted_quartic_smooth (a b : ℝ) :
    C4OnInterval (fun x => (x - a) ^ 4) (fun x => 4 * (x - a) ^ 3)
      (fun x => 12 * (x - a) ^ 2) (fun x => 24 * (x - a)) (fun _ => 24) a b where
  continuous_f := ((continuous_id.sub continuous_const).pow 4).continuousOn
  continuous_first := (continuous_const.mul ((continuous_id.sub continuous_const).pow 3)).continuousOn
  continuous_second := (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn
  continuous_third := (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  continuous_fourth := continuous_const.continuousOn
  deriv_f := by
    intro x _
    simpa [id_eq] using ((hasDerivAt_id x).sub_const a).pow 4
  deriv_first := by
    intro x _
    convert (((hasDerivAt_id x).sub_const a).pow 3).const_mul (4 : ℝ) using 1
    simp only [id_eq]
    ring
  deriv_second := by
    intro x _
    convert (((hasDerivAt_id x).sub_const a).pow 2).const_mul (12 : ℝ) using 1
    simp only [id_eq]
    ring
  deriv_third := by
    intro x _
    simpa [id_eq] using ((hasDerivAt_id x).sub_const a).const_mul (24 : ℝ)

/-- Math Workspace anchor: h-3a1ca08b65cf139f
The actual shifted fourth power witnesses the sharp degree and the fourth-order error. -/
theorem simpsonComposite_shifted_quartic {a b : ℝ} {m : ℕ} (ordered : a < b) (positive : 0 < m) :
    simpsonCompositeError (fun x => (x - a) ^ 4) m a b =
      -2 * (b - a) * (smallStep a b m) ^ 4 / 15 := by
  obtain ⟨_, _, error⟩ := simpsonComposite_remainder ordered positive (shifted_quartic_smooth a b)
  rw [error]
  ring

/-- Math Workspace anchor: h-3a1ca08b65cf139f
Every admissible uniform composite Simpson grid has algebraic precision exactly three. -/
theorem simpsonComposite_precision {a b : ℝ} {m : ℕ} (ordered : a < b) (positive : 0 < m) :
    HasAlgebraicPrecision (fun f => simpsonComposite f m a b) a b 3 := by
  constructor
  · intro p degree
    have exactness : simpsonCompositeError p.eval m a b = 0 := by
      rw [composite_error_sum ordered positive p.continuous.continuousOn]
      apply sum_eq_zero
      intro i _
      rw [simpsonError, simpsonPanel_polynomial p degree, sub_self]
    exact (sub_eq_zero.mp exactness).symm
  · let q : ℝ[X] := (X - C a) ^ 4
    refine ⟨q, ?_, ?_⟩
    · simp [q, (monic_X_sub_C a).natDegree_pow]
    · intro exactness
      have evaluates : q.eval = fun x : ℝ => (x - a) ^ 4 := by
        funext x
        simp [q]
      have h : 0 < smallStep a b m := smallStep_positive ordered positive
      have width : 0 < b - a := sub_pos.mpr ordered
      have nonzero_error : simpsonCompositeError q.eval m a b ≠ 0 := by
        rw [evaluates, simpsonComposite_shifted_quartic ordered positive]
        have strictly : 0 < 2 * (b - a) * (smallStep a b m) ^ 4 / 15 := by positivity
        linarith
      exact nonzero_error (sub_eq_zero.mpr exactness.symm)

/-- Math Workspace anchor: h-36314b7ca756a24a
Directly apply the weights on the two smallest grids and compare their signed errors. -/
theorem simpsonComposite_quartic_unit_small_meshes :
    let f := fun x : ℝ => x ^ 4
    (∫ x in (0 : ℝ)..1, f x) = 1 / 5 ∧
      simpsonComposite f 1 0 1 = 5 / 24 ∧ simpsonComposite f 2 0 1 = 77 / 384 ∧
      simpsonCompositeError f 1 0 1 = -1 / 120 ∧ simpsonCompositeError f 2 0 1 = -1 / 1920 ∧
      simpsonCompositeError f 2 0 1 = simpsonCompositeError f 1 0 1 / 16 := by
  intro f
  have first : simpsonComposite f 1 0 1 = 5 / 24 := by
    rw [simpsonComposite_weights f 0 1 (by decide : 0 < (1 : ℕ))]
    norm_num [f, Finset.sum_range_succ, gridPoint, smallStep]
  have second : simpsonComposite f 2 0 1 = 77 / 384 := by
    rw [simpsonComposite_weights f 0 1 (by decide : 0 < (2 : ℕ))]
    norm_num [f, Finset.sum_range_succ, gridPoint, smallStep]
  have integral : (∫ x in (0 : ℝ)..1, f x) = 1 / 5 := by
    dsimp only [f]
    rw [integral_pow]
    norm_num
  refine ⟨integral, first, second, ?_, ?_, ?_⟩
  all_goals norm_num [simpsonCompositeError, first, second, integral]

/-- Math Workspace anchor: h-719b0e68c59010e8
Applying the signed-error theorem to the quartic gives the value for every even `n`. -/
theorem simpsonComposite_quartic_unit_of_even {n : ℕ} (positive : 0 < n) (even : Even n) :
    simpsonCompositeError (fun x => x ^ 4) (n / 2) 0 1 = -2 / (15 * (n : ℝ) ^ 4) := by
  obtain ⟨m, hm⟩ := even
  have n_eq : n = 2 * m := by omega
  have m_pos : 0 < m := by omega
  have cast : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt m_pos)
  have half : n / 2 = m := by omega
  have from_theorem := simpsonComposite_shifted_quartic (by norm_num : (0 : ℝ) < 1) m_pos
  simp only [sub_zero] at from_theorem
  rw [half, from_theorem, n_eq]
  simp only [smallStep, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

end

end MathLibrary.NumericalAnalysis.Quadrature.Simpson
