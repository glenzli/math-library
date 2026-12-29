import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.IntervalCases

/-! # A bounded ordinary C² family with unbounded fourth mixed derivative -/

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- The oscillatory family from Exercise 17.5. -/
def mixedOscillation (ε x y : ℝ) : ℝ := ε ^ 2 * Real.cos ((x - y) / ε)

/-- Differentiate first in the first coordinate and then in the second. -/
def coordinatePartial (i j : ℕ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  iteratedDeriv j (fun v => iteratedDeriv i (fun u => f u v) x) y

private theorem x_phase (ε x y : ℝ) :
    HasDerivAt (fun u : ℝ => (u - y) / ε) (1 / ε) x :=
  ((hasDerivAt_id x).sub_const y).div_const ε

private theorem y_phase (ε x y : ℝ) :
    HasDerivAt (fun v : ℝ => (x - v) / ε) (-1 / ε) y :=
  ((hasDerivAt_id y).const_sub x).div_const ε

private theorem x_first {ε : ℝ} (he : ε ≠ 0) (x y : ℝ) :
    HasDerivAt (fun u => mixedOscillation ε u y) (-ε * Real.sin ((x - y) / ε)) x := by
  convert ((x_phase ε x y).cos.const_mul (ε ^ 2)) using 1
  field_simp

private theorem x_second {ε : ℝ} (he : ε ≠ 0) (x y : ℝ) :
    HasDerivAt (fun u : ℝ => -ε * Real.sin ((u - y) / ε)) (-Real.cos ((x - y) / ε)) x := by
  convert ((x_phase ε x y).sin.const_mul (-ε)) using 1
  field_simp

private theorem y_first {ε : ℝ} (he : ε ≠ 0) (x y : ℝ) :
    HasDerivAt (mixedOscillation ε x) (ε * Real.sin ((x - y) / ε)) y := by
  convert ((y_phase ε x y).cos.const_mul (ε ^ 2)) using 1
  field_simp

private theorem y_second {ε : ℝ} (he : ε ≠ 0) (x y : ℝ) :
    HasDerivAt (fun v : ℝ => ε * Real.sin ((x - v) / ε)) (-Real.cos ((x - y) / ε)) y := by
  convert ((y_phase ε x y).sin.const_mul ε) using 1
  field_simp

private theorem y_after_x {ε : ℝ} (he : ε ≠ 0) (x y : ℝ) :
    HasDerivAt (fun v : ℝ => -ε * Real.sin ((x - v) / ε)) (Real.cos ((x - y) / ε)) y := by
  convert ((y_phase ε x y).sin.const_mul (-ε)) using 1
  field_simp

private theorem x_derivative {ε : ℝ} (he : ε ≠ 0) (y : ℝ) :
    iteratedDeriv 1 (fun u => mixedOscillation ε u y) =
      fun x => -ε * Real.sin ((x - y) / ε) := by
  rw [iteratedDeriv_succ, iteratedDeriv_zero]
  exact funext (fun x => (x_first he x y).deriv)

private theorem xx_derivative {ε : ℝ} (he : ε ≠ 0) (y : ℝ) :
    iteratedDeriv 2 (fun u => mixedOscillation ε u y) =
      fun x => -Real.cos ((x - y) / ε) := by
  rw [iteratedDeriv_succ, x_derivative he y]
  exact funext (fun x => (x_second he x y).deriv)

private theorem y_derivative {ε : ℝ} (he : ε ≠ 0) (x : ℝ) :
    iteratedDeriv 1 (mixedOscillation ε x) = fun y => ε * Real.sin ((x - y) / ε) := by
  rw [iteratedDeriv_succ, iteratedDeriv_zero]
  exact funext (fun y => (y_first he x y).deriv)

private theorem yy_derivative {ε : ℝ} (he : ε ≠ 0) (x : ℝ) :
    iteratedDeriv 2 (mixedOscillation ε x) = fun y => -Real.cos ((x - y) / ε) := by
  rw [iteratedDeriv_succ, y_derivative he x]
  exact funext (fun y => (y_second he x y).deriv)

private theorem xy_derivative {ε : ℝ} (he : ε ≠ 0) (x y : ℝ) :
    coordinatePartial 1 1 (mixedOscillation ε) x y = Real.cos ((x - y) / ε) := by
  unfold coordinatePartial
  simp_rw [x_derivative he, iteratedDeriv_succ, iteratedDeriv_zero]
  exact (y_after_x he x y).deriv

/-- Math Workspace anchor: h-a255174ef6a9fb8e
The genuine partial derivatives of total order at most two are uniformly bounded by one. -/
theorem mixed_oscillation_c2_bound {ε : ℝ} (he : 0 < ε) (hle : ε ≤ 1)
    (i j : ℕ) (hij : i + j ≤ 2) (x y : ℝ) :
    |coordinatePartial i j (mixedOscillation ε) x y| ≤ 1 := by
  have hcos := Real.abs_cos_le_one ((x - y) / ε)
  have hsin := Real.abs_sin_le_one ((x - y) / ε)
  have εsq : ε ^ 2 ≤ 1 := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hle)]
  have ib : i ≤ 2 := by omega
  have jb : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;> try omega
  · simp only [coordinatePartial, iteratedDeriv_zero, mixedOscillation, abs_mul, abs_of_pos (pow_pos he 2)]
    exact mul_le_one₀ εsq (abs_nonneg _) hcos
  · change |iteratedDeriv 1 (fun v => iteratedDeriv 0 (fun u => mixedOscillation ε u v) x) y| ≤ 1
    simp only [iteratedDeriv_zero, y_derivative he.ne', abs_mul, abs_of_pos he]
    exact mul_le_one₀ hle (abs_nonneg _) hsin
  · simp only [coordinatePartial, iteratedDeriv_zero, yy_derivative he.ne', abs_neg]
    exact hcos
  · simp only [coordinatePartial, iteratedDeriv_zero, x_derivative he.ne', abs_mul, abs_neg, abs_of_pos he]
    exact mul_le_one₀ hle (abs_nonneg _) hsin
  · exact (xy_derivative he.ne' x y).symm ▸ hcos
  · simp only [coordinatePartial, iteratedDeriv_zero, xx_derivative he.ne', abs_neg]
    exact hcos

/-- Math Workspace anchor: h-0e21261c563eb2ec
The true fourth mixed derivative has the frequency-squared growth in the original answer. -/
theorem mixed_oscillation_fourth {ε : ℝ} (he : 0 < ε) (x y : ℝ) :
    coordinatePartial 2 2 (mixedOscillation ε) x y = Real.cos ((x - y) / ε) / ε ^ 2 := by
  have first (v : ℝ) :
      HasDerivAt (fun w : ℝ => -Real.cos ((x - w) / ε)) (-Real.sin ((x - v) / ε) / ε) v := by
    convert (y_phase ε x v).cos.neg using 1
    ring
  have second :
      HasDerivAt (fun v : ℝ => -Real.sin ((x - v) / ε) / ε) (Real.cos ((x - y) / ε) / ε ^ 2) y := by
    convert ((y_phase ε x y).sin.neg.div_const ε) using 1
    ring
  unfold coordinatePartial
  simp_rw [xx_derivative he.ne']
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
    show deriv (fun v : ℝ => -Real.cos ((x - v) / ε)) =
      fun v : ℝ => -Real.sin ((x - v) / ε) / ε from funext (fun v => (first v).deriv)]
  exact second.deriv

/-- Math Workspace anchor: h-0e21261c563eb2ec
Even at the fixed point (0,0), the fourth mixed derivative admits no common upper bound. -/
theorem mixed_oscillation_no_bound (M : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∀ i j : ℕ, i + j ≤ 2 → ∀ x y, |coordinatePartial i j (mixedOscillation ε) x y| ≤ 1) ∧
      M < |coordinatePartial 2 2 (mixedOscillation ε) 0 0| := by
  let N := max M 0
  have N0 : 0 ≤ N := le_max_right M 0
  have pos : 0 < N + 1 := by positivity
  let ε := (N + 1)⁻¹
  have he : 0 < ε := inv_pos.mpr pos
  have upper : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨ε, he, upper, fun i j hij x y => mixed_oscillation_c2_bound he upper i j hij x y, ?_⟩
  rw [mixed_oscillation_fourth he, sub_self, zero_div, Real.cos_zero, abs_of_pos (by positivity)]
  change M < 1 / ((N + 1)⁻¹) ^ 2
  rw [inv_pow, one_div, inv_inv]
  exact (le_max_left M 0).trans_lt (by nlinarith [sq_nonneg N])

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
