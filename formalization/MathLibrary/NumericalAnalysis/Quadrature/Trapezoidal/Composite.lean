import MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal.SinglePanel
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # Closed interval regularity and composite trapezoidal estimates -/

open ContinuousLinearMap Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal

private theorem closed_derivative {f g : ℝ → ℝ} {a b : ℝ} (ordered : a < b)
    (continuous_f : ContinuousOn f (Icc a b)) (continuous_g : ContinuousOn g (Icc a b))
    (interior_deriv : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) {x : ℝ} (inside : x ∈ Icc a b) :
    HasDerivWithinAt f (g x) (Icc a b) x := by
  have continuous_closure : ∀ y ∈ closure (Ioo a b), ContinuousWithinAt f (Ioo a b) y := by
    rw [closure_Ioo ordered.ne]
    exact fun y hy => (continuous_f y hy).mono Ioo_subset_Icc_self
  have continuous_coeff : Continuous (fun r : ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight r) :=
    (isBoundedBilinearMap_smulRight : IsBoundedBilinearMap ℝ _).continuous_right
  have coefficient_limit : Tendsto (fun y : ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight (g y))
      (𝓝[Ioo a b] x) (𝓝 ((1 : ℝ →L[ℝ] ℝ).smulRight (g x))) :=
    continuous_coeff.continuousAt.tendsto.comp ((continuous_g x inside).mono Ioo_subset_Icc_self)
  have derivative_limit : Tendsto (fderiv ℝ f) (𝓝[Ioo a b] x)
      (𝓝 ((1 : ℝ →L[ℝ] ℝ).smulRight (g x))) :=
    coefficient_limit.congr' (eventually_of_mem self_mem_nhdsWithin fun y hy =>
      (interior_deriv y hy).hasFDerivAt.fderiv.symm)
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← closure_Ioo ordered.ne]
  exact hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (interior_deriv y hy).differentiableAt.differentiableWithinAt)
    (convex_Ioo a b) isOpen_Ioo continuous_closure derivative_limit

/-- The endpoint extensions in the textbook are the actual derivatives within the closed interval. -/
theorem C2OnInterval.first_within {f first second : ℝ → ℝ} {a b : ℝ} (ordered : a < b)
    (smooth : C2OnInterval f first second a b) {x : ℝ} (inside : x ∈ Icc a b) :
    HasDerivWithinAt f (first x) (Icc a b) x :=
  closed_derivative ordered smooth.continuous_f smooth.continuous_first smooth.deriv_f inside

theorem C2OnInterval.second_within {f first second : ℝ → ℝ} {a b : ℝ} (ordered : a < b)
    (smooth : C2OnInterval f first second a b) {x : ℝ} (inside : x ∈ Icc a b) :
    HasDerivWithinAt (derivWithin f (Icc a b)) (second x) (Icc a b) x := by
  have within := closed_derivative ordered smooth.continuous_first smooth.continuous_second
    smooth.deriv_first inside
  exact within.congr_of_mem (fun y hy => (smooth.first_within ordered hy).derivWithin
    (uniqueDiffOn_Icc ordered y hy)) inside

/-! The numerical bound itself is `trapezoidal_error_le` from Mathlib. -/

/-- Math Workspace anchor: h-7b68ab3c361f3b9b
Adapt Mathlib's error bound to the textbook's continuous endpoint extensions. -/
theorem composite_error_bound {f first second : ℝ → ℝ} {a b M : ℝ} {n : ℕ}
    (ordered : a < b) (positive : 0 < n) (smooth : C2OnInterval f first second a b)
    (nonnegative : 0 ≤ M) (curvature : ∀ x ∈ Icc a b, |second x| ≤ M) :
    |trapezoidal_error f n a b| ≤ M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) := by
  have firstDiff : DifferentiableOn ℝ f (uIcc a b) := by
    rw [uIcc_of_le ordered.le]
    exact fun x hx => (smooth.first_within ordered hx).differentiableWithinAt
  have secondDiff : DifferentiableOn ℝ (derivWithin f (uIcc a b)) (uIcc a b) := by
    rw [uIcc_of_le ordered.le]
    exact fun x hx => (smooth.second_within ordered hx).differentiableWithinAt
  have identifiesSecond : EqOn (iteratedDerivWithin 2 f (uIcc a b)) second (uIcc a b) := by
    rw [uIcc_of_le ordered.le]
    intro x inside
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (smooth.second_within ordered inside).derivWithin (uniqueDiffOn_Icc ordered x inside)
  have secondContinuous : ContinuousOn second (uIcc a b) := by
    simpa [uIcc_of_le ordered.le] using smooth.continuous_second
  have benchmark : ∀ x, |iteratedDerivWithin 2 f (uIcc a b) x| ≤ M := by
    intro x
    by_cases hx : x ∈ Icc a b
    · rw [identifiesSecond (by simpa [uIcc_of_le ordered.le] using hx)]
      exact curvature x hx
    · have outside : x ∉ closure (uIcc a b) := by
        simpa [uIcc_of_le ordered.le, isClosed_Icc.closure_eq] using hx
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ,
        derivWithin_zero_of_notMem_closure outside, abs_zero]
      exact nonnegative
  simpa [abs_of_pos (sub_pos.mpr ordered), mul_comm M] using
    trapezoidal_error_le firstDiff secondDiff
      (secondContinuous.congr identifiesSecond).intervalIntegrable benchmark positive

theorem composite_bound_forms {a b M : ℝ} {n : ℕ} (positive : 0 < n) :
    let h := (b - a) / (n : ℝ)
    (n : ℝ) * M * h ^ 3 / 12 = M * (b - a) / 12 * h ^ 2 ∧
      M * (b - a) / 12 * h ^ 2 = M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) := by
  intro h
  have n_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt positive)
  dsimp [h]
  constructor <;> field_simp

private theorem C2OnInterval.restrict {f first second : ℝ → ℝ} {a b c d : ℝ}
    (smooth : C2OnInterval f first second a b) (left : a ≤ c) (right : d ≤ b) :
    C2OnInterval f first second c d where
  continuous_f := smooth.continuous_f.mono (Icc_subset_Icc left right)
  continuous_first := smooth.continuous_first.mono (Icc_subset_Icc left right)
  continuous_second := smooth.continuous_second.mono (Icc_subset_Icc left right)
  deriv_f := fun x hx => smooth.deriv_f x ⟨left.trans_lt hx.1, hx.2.trans_le right⟩
  deriv_first := fun x hx => smooth.deriv_first x ⟨left.trans_lt hx.1, hx.2.trans_le right⟩

/-- Sum the actual signed panel errors when the second derivative is constant. -/
theorem composite_constant_second_error {f first : ℝ → ℝ} {a b κ : ℝ} {n : ℕ}
    (ordered : a < b) (positive : 0 < n) (smooth : C2OnInterval f first (fun _ => κ) a b) :
    trapezoidal_error f n a b = κ * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) := by
  let h := (b - a) / (n : ℝ)
  have n_pos : (0 : ℝ) < n := by exact_mod_cast positive
  have h_pos : 0 < h := div_pos (sub_pos.mpr ordered) n_pos
  have last : a + (n : ℝ) * h = b := by
    dsimp [h]
    field_simp
    ring
  have hf : IntervalIntegrable f volume a (a + (n : ℝ) * h) := by
    rw [last]
    have continuous : ContinuousOn f (uIcc a b) := by
      simpa [uIcc_of_le ordered.le] using smooth.continuous_f
    exact continuous.intervalIntegrable
  have sums := sum_trapezoidal_error_adjacent_intervals positive hf
  rw [last] at sums
  rw [← sums]
  calc
    _ = ∑ _i ∈ Finset.range n, κ * h ^ 3 / 12 := by
      apply Finset.sum_congr rfl
      intro i member
      have i_lt := Finset.mem_range.mp member
      have step_le : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i_lt
      have panel_left : a ≤ a + (i : ℝ) * h := le_add_of_nonneg_right (by positivity)
      have panel_right : a + ((i : ℝ) + 1) * h ≤ b := by
        rw [← last]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right step_le h_pos.le)
      have panel_ordered : a + (i : ℝ) * h < a + ((i : ℝ) + 1) * h := by
        rw [add_mul, one_mul, ← add_assoc]
        exact lt_add_of_pos_right _ h_pos
      rw [single_panel_constant_second_error panel_ordered (smooth.restrict panel_left panel_right)]
      ring
    _ = _ := by
      simp [Finset.sum_const, nsmul_eq_mul]
      dsimp [h]
      field_simp

private theorem affine_smooth (a b : ℝ) :
    C2OnInterval (fun x => 3 - 2 * x) (fun _ => -2) (fun _ => 0) a b := by
  refine ⟨(continuous_const.sub (continuous_const.mul continuous_id)).continuousOn,
    continuous_const.continuousOn, continuous_const.continuousOn, ?_, ?_⟩
  · intro x _
    convert (hasDerivAt_const x (3 : ℝ)).sub ((hasDerivAt_id x).const_mul 2) using 1
    norm_num
  · intro x _
    exact hasDerivAt_const x (-2)

private theorem concave_smooth (a b : ℝ) :
    C2OnInterval (fun x => 3 - 2 * x - x ^ 2) (fun x => -2 - 2 * x) (fun _ => -2) a b := by
  refine ⟨((continuous_const.sub (continuous_const.mul continuous_id)).sub (continuous_id.pow 2)).continuousOn,
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn,
    continuous_const.continuousOn, ?_, ?_⟩
  · intro x _
    convert ((hasDerivAt_const x (3 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).sub
      ((hasDerivAt_id x).pow 2) using 1
    norm_num
  · intro x _
    convert (hasDerivAt_const x (-2 : ℝ)).sub ((hasDerivAt_id x).const_mul 2) using 1
    norm_num

/-- Math Workspace anchor: h-29b1c66763b1afdf
The three-panel sum gives the stated value from the endpoint and two interior samples. -/
theorem affine_three_panels : trapezoidal_integral (fun x => 3 - 2 * x) 3 (-1) 2 = 6 := by
  norm_num [trapezoidal_integral, Finset.sum_range_succ]

/-- Math Workspace anchor: h-29b1c66763b1afdf
Zero curvature makes the same value exact for every positive panel count. -/
theorem affine_all_panels {n : ℕ} (positive : 0 < n) :
    trapezoidal_integral (fun x => 3 - 2 * x) n (-1) 2 = 6 := by
  have exactAt (m : ℕ) (m_pos : 0 < m) :
      trapezoidal_integral (fun x => 3 - 2 * x) m (-1) 2 = ∫ x in (-1 : ℝ)..2, 3 - 2 * x := by
    have zeroBound : |trapezoidal_error (fun x => 3 - 2 * x) m (-1) 2| ≤ 0 := by
      simpa using composite_error_bound (M := 0) (by norm_num) m_pos (affine_smooth (-1) 2)
        le_rfl (by simp)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm zeroBound (abs_nonneg _)))
  rw [exactAt n positive, ← exactAt 3 (by decide), affine_three_panels]

/-- Math Workspace anchor: h-29b1c66763b1afdf
The concave quadratic error comes from summing the signed kernel identity on the panels. -/
theorem concave_quadratic_error {n : ℕ} (positive : 0 < n) :
    trapezoidal_error (fun x => 3 - 2 * x - x ^ 2) n (-1) 2 = -9 / (2 * (n : ℝ) ^ 2) := by
  rw [composite_constant_second_error (by norm_num) positive (concave_smooth (-1) 2)]
  ring

end MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal
