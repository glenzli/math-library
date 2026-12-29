import MathLibrary.NumericalAnalysis.Quadrature.Simpson.Panel.Exactness
import MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal.Composite

/-! # Composite Simpson weights and two trapezoidal grids -/

open Finset MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal

namespace MathLibrary.NumericalAnalysis.Quadrature.Simpson

noncomputable section

/-- Fine mesh spacing when there are `m` Simpson panels and `2*m` subintervals. -/
def smallStep (a b : ℝ) (m : ℕ) : ℝ := (b - a) / (2 * (m : ℝ))

/-- Node number `i` of the uniform mesh, including the endpoints. -/
def gridPoint (a h : ℝ) (i : ℕ) : ℝ := a + (i : ℝ) * h

@[simp] theorem gridPoint_zero (a h : ℝ) : gridPoint a h 0 = a := by simp [gridPoint]

theorem gridPoint_last {a b : ℝ} {m : ℕ} (positive : 0 < m) :
    gridPoint a (smallStep a b m) (2 * m) = b := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt positive)
  simp only [gridPoint, smallStep, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

private theorem gridPoint_even (a h : ℝ) (i : ℕ) :
    gridPoint a h (2 * i) = gridPoint a (2 * h) i := by
  simp only [gridPoint, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem gridPoint_panelMidpoint (a h : ℝ) (i : ℕ) :
    panelMidpoint (gridPoint a h (2 * i)) (gridPoint a h (2 * (i + 1))) =
      gridPoint a h (2 * i + 1) := by
  simp only [panelMidpoint, gridPoint, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem gridPoint_panelHalfWidth (a h : ℝ) (i : ℕ) :
    panelHalfWidth (gridPoint a h (2 * i)) (gridPoint a h (2 * (i + 1))) = h := by
  simp only [panelHalfWidth, gridPoint, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Math Workspace anchor: h-e50eb06576ba0aad
Composite Simpson is the sum of the adjacent three-sample panels. -/
def simpsonComposite (f : ℝ → ℝ) (m : ℕ) (a b : ℝ) : ℝ :=
  ∑ i ∈ range m, simpsonPanel f (gridPoint a (smallStep a b m) (2 * i))
    (gridPoint a (smallStep a b m) (2 * (i + 1)))

private theorem sum_panel_endpoints (g : ℕ → ℝ) {m : ℕ} (positive : 0 < m) :
    (∑ i ∈ range m, (g i + g (i + 1))) =
      g 0 + 2 * (∑ i ∈ range (m - 1), g (i + 1)) + g m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [sum_add_distrib, sum_range_succ' g, sum_range_succ (fun i => g (i + 1))]
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

/-- Math Workspace anchor: h-e50eb06576ba0aad
The two global endpoints have weight one, the interior even nodes have weight two,
and the odd nodes have weight four. -/
theorem simpsonComposite_weights (f : ℝ → ℝ) {m : ℕ} (a b : ℝ) (positive : 0 < m) :
    let h := smallStep a b m
    simpsonComposite f m a b = h / 3 * (f a +
      4 * (∑ i ∈ range m, f (gridPoint a h (2 * i + 1))) +
      2 * (∑ i ∈ range (m - 1), f (gridPoint a h (2 * (i + 1)))) + f b) := by
  intro h
  change (∑ i ∈ range m, simpsonPanel f (gridPoint a h (2 * i))
    (gridPoint a h (2 * (i + 1)))) = _
  simp_rw [simpsonPanel, gridPoint_panelHalfWidth, gridPoint_panelMidpoint]
  rw [← mul_sum]
  have regroup : ∀ i : ℕ,
      f (gridPoint a h (2 * i)) + 4 * f (gridPoint a h (2 * i + 1)) +
          f (gridPoint a h (2 * (i + 1))) =
        (f (gridPoint a h (2 * i)) + f (gridPoint a h (2 * (i + 1)))) +
          4 * f (gridPoint a h (2 * i + 1)) := by
    intro i
    ring
  simp_rw [regroup]
  rw [sum_add_distrib, ← mul_sum, sum_panel_endpoints (fun i => f (gridPoint a h (2 * i))) positive]
  simp only [mul_zero, gridPoint_zero]
  rw [show gridPoint a h (2 * m) = b from gridPoint_last positive]
  ring

private theorem sum_even_odd (g : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m, (g (2 * i) + g (2 * i + 1))) = ∑ i ∈ range (2 * m), g i := by
  induction m with
  | zero => simp
  | succ m induction_hypothesis =>
    rw [sum_range_succ, induction_hypothesis, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      sum_range_succ, sum_range_succ]
    ring

/-- Math Workspace anchor: h-628754be50c18f8e
Two nested trapezoidal grids give the composite Simpson value on the finer grid. -/
theorem simpsonComposite_from_trapezoids (f : ℝ → ℝ) {m : ℕ} (a b : ℝ)
    (positive : 0 < m) :
    simpsonComposite f m a b =
      (4 * trapezoidal_integral f (2 * m) a b - trapezoidal_integral f m a b) / 3 := by
  let h := smallStep a b m
  let fine := fun i : ℕ => trapezoidal_integral f 1 (gridPoint a h i) (gridPoint a h (i + 1))
  let coarse := fun i : ℕ => trapezoidal_integral f 1 (gridPoint a (2 * h) i)
    (gridPoint a (2 * h) (i + 1))
  have fine_sum : ∑ i ∈ range (2 * m), fine i = trapezoidal_integral f (2 * m) a b := by
    have sum := sum_trapezoidal_integral_adjacent_intervals
      (f := f) (a := a) (h := h) (show 0 < 2 * m by omega)
    calc
      (∑ i ∈ range (2 * m), fine i) =
          trapezoidal_integral f (2 * m) a (gridPoint a h (2 * m)) := by
        simpa only [fine, gridPoint, Nat.cast_add, Nat.cast_one] using sum
      _ = trapezoidal_integral f (2 * m) a b := by rw [gridPoint_last positive]
  have coarse_sum : ∑ i ∈ range m, coarse i = trapezoidal_integral f m a b := by
    have sum := sum_trapezoidal_integral_adjacent_intervals
      (f := f) (a := a) (h := 2 * h) positive
    calc
      (∑ i ∈ range m, coarse i) = trapezoidal_integral f m a (gridPoint a (2 * h) m) := by
        simpa only [coarse, gridPoint, Nat.cast_add, Nat.cast_one] using sum
      _ = trapezoidal_integral f m a b := by rw [← gridPoint_even, gridPoint_last positive]
  have panel (i : ℕ) :
      simpsonPanel f (gridPoint a h (2 * i)) (gridPoint a h (2 * (i + 1))) =
        (4 * (fine (2 * i) + fine (2 * i + 1)) - coarse i) / 3 := by
    rw [simpsonPanel_from_trapezoids, gridPoint_panelMidpoint]
    simp only [fine, coarse, show (2 * i + 1) + 1 = 2 * (i + 1) by omega,
      ← gridPoint_even]
  change (∑ i ∈ range m, simpsonPanel f (gridPoint a h (2 * i))
    (gridPoint a h (2 * (i + 1)))) = _
  simp_rw [panel, div_eq_mul_inv]
  rw [← sum_mul, sum_sub_distrib, ← mul_sum, sum_even_odd, fine_sum, coarse_sum]

/-- The shifted quadratic has constant second derivative two on each closed interval. -/
private theorem shifted_square_smooth (a b : ℝ) :
    C2OnInterval (fun x => (x - a) ^ 2) (fun x => 2 * (x - a)) (fun _ => 2) a b where
  continuous_f := ((continuous_id.sub continuous_const).pow 2).continuousOn
  continuous_first := (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  continuous_second := continuous_const.continuousOn
  deriv_f := by
    intro x _
    convert ((hasDerivAt_id x).sub_const a).pow 2 using 1
    simp only [id_eq]
    ring
  deriv_first := by
    intro x _
    simpa using ((hasDerivAt_id x).sub_const a).const_mul (2 : ℝ)

private theorem constant_trapezoidal (a b c : ℝ) {n : ℕ} (ordered : a < b)
    (positive : 0 < n) : trapezoidal_integral (fun _ => c) n a b = (b - a) * c := by
  have smooth : C2OnInterval (fun _ => c) (fun _ => 0) (fun _ => 0) a b := {
    continuous_f := continuous_const.continuousOn
    continuous_first := continuous_const.continuousOn
    continuous_second := continuous_const.continuousOn
    deriv_f := fun x _ => hasDerivAt_const x c
    deriv_first := fun x _ => hasDerivAt_const x 0 }
  have exactness := composite_constant_second_error ordered positive smooth
  simpa [trapezoidal_error, intervalIntegral.integral_const, smul_eq_mul, sub_eq_zero]
    using exactness

/-- Math Workspace anchor: h-33961d0c73329905
The coarse-grid quadratic error is four times the positive fine-grid error. -/
theorem shifted_square_error_ratio {a b : ℝ} {m : ℕ} (ordered : a < b) (positive : 0 < m) :
    let q := fun x : ℝ => (x - a) ^ 2
    let e := trapezoidal_error q (2 * m) a b
    0 < e ∧ trapezoidal_error q m a b = 4 * e := by
  intro q e
  have h₂ : 0 < 2 * m := by omega
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt positive)
  have denominator_pos : (0 : ℝ) < (↑(2 * m) : ℝ) := by exact_mod_cast h₂
  have width := sub_pos.mpr ordered
  change 0 < trapezoidal_error q (2 * m) a b ∧
    trapezoidal_error q m a b = 4 * trapezoidal_error q (2 * m) a b
  rw [composite_constant_second_error ordered h₂ (shifted_square_smooth a b),
    composite_constant_second_error ordered positive (shifted_square_smooth a b)]
  constructor
  · positivity
  · simp only [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring

/-- Math Workspace anchor: h-628754be50c18f8e
Exactness on all constants and on the actual shifted square determines both coefficients. -/
theorem trapezoidal_refinement_coefficients {a b : ℝ} {m : ℕ} (ordered : a < b)
    (positive : 0 < m) (A B : ℝ) :
    let q := fun x : ℝ => (x - a) ^ 2
    ((∀ c : ℝ, A * trapezoidal_integral (fun _ => c) (2 * m) a b +
        B * trapezoidal_integral (fun _ => c) m a b = (∫ _ in a..b, c)) ∧
      A * trapezoidal_integral q (2 * m) a b + B * trapezoidal_integral q m a b =
        (∫ x in a..b, q x)) ↔ A = 4 / 3 ∧ B = -1 / 3 := by
  intro q
  have h₂ : 0 < 2 * m := by omega
  have length : b - a ≠ 0 := ne_of_gt (sub_pos.mpr ordered)
  let I := ∫ x in a..b, q x
  let e := trapezoidal_error q (2 * m) a b
  have ratio := shifted_square_error_ratio ordered positive
  change 0 < e ∧ trapezoidal_error q m a b = 4 * e at ratio
  have fine : trapezoidal_integral q (2 * m) a b = I + e := by
    simp only [I, e, trapezoidal_error]
    ring
  have coarse : trapezoidal_integral q m a b = I + 4 * e := by
    have h := ratio.2
    unfold trapezoidal_error at h
    change trapezoidal_integral q m a b - I = 4 * e at h
    linarith
  constructor
  · rintro ⟨constants, square⟩
    have constant_one := constants 1
    rw [constant_trapezoidal a b 1 ordered h₂,
      constant_trapezoidal a b 1 ordered positive] at constant_one
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at constant_one
    have sum_one : A + B = 1 := by
      apply (mul_right_cancel₀ length)
      linear_combination constant_one
    change A * trapezoidal_integral q (2 * m) a b + B * trapezoidal_integral q m a b = I at square
    rw [fine, coarse] at square
    have sum_curvature : A + 4 * B = 0 := by
      apply (mul_right_cancel₀ (ne_of_gt ratio.1))
      linear_combination square - I * sum_one
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    constructor
    · intro c
      rw [constant_trapezoidal a b c ordered h₂, constant_trapezoidal a b c ordered positive,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    · change 4 / 3 * trapezoidal_integral q (2 * m) a b +
        (-1 / 3) * trapezoidal_integral q m a b = I
      rw [fine, coarse]
      ring

end

end MathLibrary.NumericalAnalysis.Quadrature.Simpson
