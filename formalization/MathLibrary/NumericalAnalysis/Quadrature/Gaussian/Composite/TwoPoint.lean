import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Legendre.Reference
import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Remainder.General
import MathLibrary.NumericalAnalysis.Quadrature.Simpson.Composite.Refinement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.ContinuousMap.Compact

/-! # The composite two-point Gauss–Legendre rule and its fourth-derivative error -/

open Polynomial Finset MeasureTheory intervalIntegral
open Set (Icc_subset_Icc Ioo_subset_Icc_self)
open MathLibrary.NumericalAnalysis.Interpolation

namespace MathLibrary.NumericalAnalysis.Quadrature.Gaussian

noncomputable section

private theorem reference_eval_eq (f : ℝ → ℝ) :
    gaussLegendreTwo.eval f = (gaussianRule legendreWeight 2).eval f := by
  obtain ⟨e, matching⟩ := gaussLegendreTwo.gaussian_unique legendreWeight (by decide)
    gaussLegendreTwo_admissible gaussLegendreTwo_precision.1
  simp only [Rule.eval]
  calc
    _ = ∑ i, (gaussianRule legendreWeight 2).weights (e i) *
        f ((gaussianRule legendreWeight 2).nodes (e i)) :=
      sum_congr rfl fun i _ => by rw [(matching i).1, (matching i).2]
    _ = _ := Equiv.sum_comp e (fun i => (gaussianRule legendreWeight 2).weights i *
      f ((gaussianRule legendreWeight 2).nodes i))

private theorem reference_squared_norm :
    polynomialIntegral legendreWeight (orthogonalPolynomial legendreWeight 2 ^ 2) = 8 / 45 := by
  have h := gaussian_top_monomial_error legendreWeight (n := 2) (by decide)
  rw [← reference_eval_eq] at h
  have h' : polynomialIntegral legendreWeight (X ^ 4) - gaussLegendreTwo.eval (fun x => x ^ 4) =
      polynomialIntegral legendreWeight (orthogonalPolynomial legendreWeight 2 ^ 2) := by
    simpa only [polynomialIntegral_apply, eval_pow, eval_X] using h
  exact h'.symm.trans gaussLegendreTwo_quartic_comparison.2.1

/-- Math Workspace anchor: h-e9db34e373e38976
Both panel weights equal the half-width; the offsets from the midpoint are
the half-width times `±two_node`, where `two_node = 1/√3`. -/
def gaussLegendreTwoPanel (a b : ℝ) : Rule 2 :=
  let c := (a + b) / 2
  let k := (b - a) / 2
  ⟨![c - k * two_node, c + k * two_node], fun _ => k⟩

private theorem panel_affine (a b : ℝ) (f : ℝ → ℝ) :
    (gaussLegendreTwoPanel a b).eval f = (b - a) / 2 *
      gaussLegendreTwo.eval (fun t => (f ((a + b) / 2 + (b - a) / 2 * t))) := by
  rw [Rule.eval, Rule.eval, Fin.sum_univ_two, Fin.sum_univ_two]
  let k := (b - a) / 2
  let c := (a + b) / 2
  change k * f (c - k * two_node) + k * f (c + k * two_node) =
    k * (1 * f (c + k * -two_node) + 1 * f (c + k * two_node))
  rw [mul_neg, ← sub_eq_add_neg, one_mul, one_mul, mul_add]

/-- Math Workspace anchor: h-02aafac4c3d1f388
The signed panel error is the fourth derivative at a point of that panel times `h^5/4320`. -/
theorem gaussLegendreTwoPanel_error {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b : ℝ}
    (ordered : a < b) (smooth : ClosedIntervalDerivatives f d 4 a b) :
    ∃ ξ ∈ Set.Icc a b, (∫ x in a..b, f x) - (gaussLegendreTwoPanel a b).eval f =
      (b - a) ^ 5 * d 4 ξ / 4320 := by
  let k := (b - a) / 2
  let c := (a + b) / 2
  have positive : 0 < k := div_pos (sub_pos.mpr ordered) (by norm_num)
  let φ := fun t => c + k * t
  let g := fun t => f (φ t)
  let e := fun j t => k ^ j * d j (φ t)
  have closed (t : ℝ) (ht : t ∈ Set.Icc (-1) 1) : φ t ∈ Set.Icc a b := by
    have lower := mul_le_mul_of_nonneg_left ht.1 positive.le
    have upper := mul_le_mul_of_nonneg_left ht.2 positive.le
    change a ≤ c + k * t ∧ c + k * t ≤ b
    dsimp [c, k] at *
    constructor <;> linarith
  have interior (t : ℝ) (ht : t ∈ Set.Ioo (-1) 1) : φ t ∈ Set.Ioo a b := by
    have lower := mul_lt_mul_of_pos_left ht.1 positive
    have upper := mul_lt_mul_of_pos_left ht.2 positive
    change a < c + k * t ∧ c + k * t < b
    dsimp [c, k] at *
    constructor <;> linarith
  have g_smooth : ClosedIntervalDerivatives g e (2 * 2) (-1) 1 := by
    refine ⟨?_, ?_, ?_⟩
    · ext t
      simp [e, g, smooth.value]
    · intro j hj
      have continuous : Continuous φ := by dsimp [φ]; fun_prop
      exact continuousOn_const.mul ((smooth.continuous j hj).comp continuous.continuousOn closed)
    · intro j hj t ht
      have affine_derivative : HasDerivAt φ k t := by
        simpa only [φ, id_eq, mul_one] using (((hasDerivAt_id t).const_mul k).const_add c)
      have dg := ((smooth.next j hj _ (interior t ht)).comp t affine_derivative).const_mul (k ^ j)
      convert dg using 1
      dsimp [e]
      rw [pow_succ]
      ring
  obtain ⟨t, ht, raw⟩ := gaussian_remainder legendreWeight (n := 2) (by decide) g_smooth
  have substitution : k * weightedIntegral (fun _ => 1) (-1) 1 g = ∫ x in a..b, f x := by
    simp only [weightedIntegral, one_mul, g, φ]
    have h := smul_integral_comp_add_mul f (a := -1) (b := 1) k c
    have lower : c + k * (-1) = a := by dsimp [c, k]; ring
    have upper : c + k * 1 = b := by dsimp [c, k]; ring
    rw [lower, upper] at h
    exact h
  have reduction : (∫ x in a..b, f x) - (gaussLegendreTwoPanel a b).eval f =
      k * (weightedIntegral (fun _ => 1) (-1) 1 g - (gaussianRule legendreWeight 2).eval g) := by
    rw [← substitution, panel_affine]
    change k * weightedIntegral (fun _ => 1) (-1) 1 g - k * gaussLegendreTwo.eval g = _
    rw [reference_eval_eq, mul_sub]
  refine ⟨φ t, closed t ht, ?_⟩
  rw [reduction, raw, reference_squared_norm]
  norm_num [e, k, Nat.factorial]
  ring

private def mesh (a b : ℝ) (m : ℕ) : ℕ → ℝ :=
  Simpson.gridPoint a ((b - a) / (m : ℝ))

private theorem mesh_start (a b : ℝ) (m : ℕ) : mesh a b m 0 = a := Simpson.gridPoint_zero _ _

private theorem mesh_end {a b : ℝ} {m : ℕ} (positive : 0 < m) : mesh a b m m = b := by
  have m_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  simp only [mesh, Simpson.gridPoint]
  field_simp
  ring

private theorem mesh_increasing {a b : ℝ} {m : ℕ} (ordered : a < b) (positive : 0 < m) :
    StrictMono (mesh a b m) := by
  intro i j hij
  have step : 0 < (b - a) / (m : ℝ) := div_pos (sub_pos.mpr ordered) (Nat.cast_pos.mpr positive)
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) step) a

/-- Math Workspace anchor: h-e9db34e373e38976
The composite sum uses the transformed two-node formula on each equal panel. -/
def gaussLegendreTwoComposite (f : ℝ → ℝ) (m : ℕ) (a b : ℝ) : ℝ :=
  ∑ i ∈ range m, (gaussLegendreTwoPanel (mesh a b m i) (mesh a b m (i + 1))).eval f

private def panelError (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ t in a..b, f t) - (gaussLegendreTwoPanel a b).eval f

private theorem composite_sum_error {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (ordered : a < b) (positive : 0 < m) (continuous : ContinuousOn f (Set.Icc a b)) :
    (∫ x in a..b, f x) - gaussLegendreTwoComposite f m a b =
      ∑ i ∈ range m, panelError f (mesh a b m i) (mesh a b m (i + 1)) := by
  have mono := (mesh_increasing ordered positive).monotone
  have integrable (i : ℕ) (hi : i < m) :
      IntervalIntegrable f volume (mesh a b m i) (mesh a b m (i + 1)) := by
    have left := mono (Nat.zero_le i)
    have right := mono (Nat.succ_le_of_lt hi)
    rw [mesh_start] at left
    rw [mesh_end positive] at right
    exact (continuous.mono (Icc_subset_Icc left right)).intervalIntegrable_of_Icc (mono (Nat.le_succ i))
  have sum := sum_integral_adjacent_intervals integrable
  rw [mesh_start, mesh_end positive] at sum
  simp only [gaussLegendreTwoComposite, panelError]
  rw [← sum, sum_sub_distrib]

private theorem panel_error_in_whole {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b : ℝ} {m i : ℕ}
    (ordered : a < b) (positive : 0 < m) (smooth : ClosedIntervalDerivatives f d 4 a b)
    (inside : i < m) :
    ∃ ξ ∈ Set.Icc a b, panelError f (mesh a b m i) (mesh a b m (i + 1)) =
      ((b - a) / (m : ℝ)) ^ 5 * d 4 ξ / 4320 := by
  have increasing := mesh_increasing ordered positive
  have left := increasing.monotone (Nat.zero_le i)
  have right := increasing.monotone (Nat.succ_le_of_lt inside)
  rw [mesh_start] at left
  rw [mesh_end positive] at right
  have subset := Icc_subset_Icc left right
  have restricted : ClosedIntervalDerivatives f d 4 (mesh a b m i) (mesh a b m (i + 1)) :=
    ⟨smooth.value, fun k hk => (smooth.continuous k hk).mono subset,
      fun k hk t ht => smooth.next k hk t ⟨left.trans_lt ht.1, ht.2.trans_le right⟩⟩
  obtain ⟨t, ht, error⟩ := gaussLegendreTwoPanel_error (increasing (Nat.lt_succ_self i)) restricted
  have width : mesh a b m (i + 1) - mesh a b m i = (b - a) / (m : ℝ) := by
    simp only [mesh, Simpson.gridPoint, Nat.cast_add, Nat.cast_one]
    ring
  rw [width] at error
  exact ⟨t, subset ht, error⟩

private theorem composite_error_bound {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b M : ℝ}
    {m : ℕ} (ordered : a < b) (positive : 0 < m) (smooth : ClosedIntervalDerivatives f d 4 a b)
    (bound : ∀ t ∈ Set.Icc a b, |d 4 t| ≤ M) :
    |(∫ x in a..b, f x) - gaussLegendreTwoComposite f m a b| ≤
      (b - a) ^ 5 * M / (4320 * (m : ℝ) ^ 4) := by
  have continuous : ContinuousOn f (Set.Icc a b) := smooth.value ▸ smooth.continuous 0 (by decide)
  rw [composite_sum_error ordered positive continuous]
  let h := (b - a) / (m : ℝ)
  have step : 0 < h := div_pos (sub_pos.mpr ordered) (Nat.cast_pos.mpr positive)
  have m_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  calc
    _ ≤ ∑ i ∈ range m, |panelError f (mesh a b m i) (mesh a b m (i + 1))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range m, h ^ 5 * M / 4320 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨t, ht, error⟩ := panel_error_in_whole ordered positive smooth (mem_range.mp hi)
      rw [error, abs_div, abs_mul, abs_of_nonneg (pow_nonneg step.le 5), abs_of_nonneg (by norm_num : 0 ≤ (4320 : ℝ))]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (bound t ht) (pow_nonneg step.le 5))
        (by norm_num)
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      dsimp [h]
      field_simp

/-- Math Workspace anchor: h-e9db34e373e38976
The complete mesh error bound, using the supremum norm on the closed interval. -/
theorem gaussLegendreTwoComposite_abs_le {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b : ℝ}
    {m : ℕ} (ordered : a < b) (positive : 0 < m) (smooth : ClosedIntervalDerivatives f d 4 a b) :
    let derivativeOn : C(Set.Icc a b, ℝ) :=
      ⟨fun t => d 4 t, continuousOn_iff_continuous_restrict.mp (smooth.continuous 4 le_rfl)⟩
    |(∫ x in a..b, f x) - gaussLegendreTwoComposite f m a b| ≤
      (b - a) ^ 5 * ‖derivativeOn‖ / (4320 * (m : ℝ) ^ 4) := by
  intro derivativeOn
  exact composite_error_bound ordered positive smooth (fun t ht => derivativeOn.norm_coe_le_norm ⟨t, ht⟩)

/-- Math Workspace anchor: h-02aafac4c3d1f388
A strictly positive fourth derivative makes every panel, hence the sum, an underestimate. -/
theorem gaussLegendreTwoComposite_lt_integral {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b : ℝ}
    {m : ℕ} (ordered : a < b) (positive : 0 < m) (smooth : ClosedIntervalDerivatives f d 4 a b)
    (derivative_pos : ∀ t ∈ Set.Icc a b, 0 < d 4 t) :
    gaussLegendreTwoComposite f m a b < ∫ x in a..b, f x := by
  apply sub_pos.mp
  have continuous : ContinuousOn f (Set.Icc a b) := smooth.value ▸ smooth.continuous 0 (by decide)
  rw [composite_sum_error ordered positive continuous]
  apply sum_pos _ (nonempty_range_iff.mpr positive.ne')
  intro i hi
  obtain ⟨t, ht, error⟩ := panel_error_in_whole ordered positive smooth (mem_range.mp hi)
  rw [error]
  exact div_pos (mul_pos (pow_pos (div_pos (sub_pos.mpr ordered) (Nat.cast_pos.mpr positive)) _)
    (derivative_pos t ht)) (by norm_num)

/-- Math Workspace anchor: h-02aafac4c3d1f388
The conservative bound for the exponential and the actual direction of the error. -/
theorem gaussLegendreTwoComposite_exp {m : ℕ} (positive : 0 < m) :
    |(∫ x in (0 : ℝ)..1, Real.exp x) - gaussLegendreTwoComposite Real.exp m 0 1| ≤
      3 / (4320 * (m : ℝ) ^ 4) ∧
    gaussLegendreTwoComposite Real.exp m 0 1 < ∫ x in (0 : ℝ)..1, Real.exp x := by
  have smooth : ClosedIntervalDerivatives Real.exp (fun _ => Real.exp) 4 0 1 :=
    ⟨rfl, fun _ _ => Real.continuous_exp.continuousOn, fun _ _ t _ => Real.hasDerivAt_exp t⟩
  have bound (t : ℝ) (ht : t ∈ Set.Icc 0 1) : |Real.exp t| ≤ 3 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr ht.2).trans Real.exp_one_lt_three.le
  have error := composite_error_bound (by norm_num : (0 : ℝ) < 1) positive smooth bound
  exact ⟨by simpa using error, gaussLegendreTwoComposite_lt_integral
    (by norm_num) positive smooth (fun t _ => Real.exp_pos t)⟩

/-- Math Workspace anchor: h-02aafac4c3d1f388
Six is the least positive panel count certified by the specified conservative bound. -/
theorem exp_conservative_mesh_iff {m : ℕ} (positive : 0 < m) :
    (3 : ℝ) / (4320 * (m : ℝ) ^ 4) ≤ 1 / 1000000 ↔ 6 ≤ m := by
  have m_pos : (0 : ℝ) < m := Nat.cast_pos.mpr positive
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4320 * (m : ℝ) ^ 4)]
  constructor
  · intro bound
    by_contra! small
    have m_le : (m : ℝ) ≤ 5 := by exact_mod_cast (show m ≤ 5 by omega)
    have power := pow_le_pow_left₀ m_pos.le m_le 4
    norm_num at power
    linarith
  · intro large
    have m_ge : (6 : ℝ) ≤ m := by exact_mod_cast large
    have power := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) m_ge 4
    norm_num at power
    linarith

end

end MathLibrary.NumericalAnalysis.Quadrature.Gaussian
