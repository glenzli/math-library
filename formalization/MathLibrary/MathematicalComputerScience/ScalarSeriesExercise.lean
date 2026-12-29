import MathLibrary.MathematicalComputerScience.CNFParseGeneratingSeries
import Mathlib.RingTheory.PowerSeries.Schroder
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! The single-equation example, with the derivative in a distinct polynomial variable. -/

set_option autoImplicit false

open scoped BigOperators

namespace MathLibrary.MathematicalComputerScience.ContextFree

open PowerSeries

/-- Math Workspace anchor: h-e95fe8b5a5578e6e (scalar_series_coefficient_recurrence). -/
theorem scalar_series_coefficient_recurrence (y : PowerSeries ℚ) (zero : coeff 0 y = 0)
    (equation : y = X + X*y + y*y) (n : ℕ) :
    coeff (n+1) y = (if n = 0 then 1 else 0) + coeff n y +
      ∑ cut ∈ cykCutSet (n+1), coeff cut y * coeff (n+1-cut) y := by
  have coefficient := congrArg (coeff (n+1)) equation
  rw [map_add,map_add,coeff_X,coeff_succ_X_mul,coeff_mul_positive_cuts y y zero zero] at coefficient
  simpa using coefficient

private theorem scalar_series_unique_aux (y z : PowerSeries ℚ) (yZero : coeff 0 y = 0) (zZero : coeff 0 z = 0)
    (yEquation : y = X+X*y+y*y) (zEquation : z = X+X*z+z*z) : y = z := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n smaller =>
    cases n with
    | zero => exact yZero.trans zZero.symm
    | succ n =>
      rw [scalar_series_coefficient_recurrence y yZero yEquation n,
        scalar_series_coefficient_recurrence z zZero zEquation n,
        smaller n (Nat.lt_succ_self n)]
      congr 1
      apply Finset.sum_congr rfl
      intro cut fits
      obtain ⟨positive,less⟩ := mem_cykCutSet.mp fits
      rw [smaller cut less,smaller (n+1-cut) (by omega)]

noncomputable def scalarSchroderSolution : PowerSeries ℚ :=
  X * PowerSeries.map (Nat.castRingHom ℚ) PowerSeries.largeSchroderSeries

theorem scalarSchroderSolution_zero : coeff 0 scalarSchroderSolution = 0 := by
  rw [scalarSchroderSolution,coeff_zero_X_mul]

theorem scalarSchroderSolution_equation :
    scalarSchroderSolution = X + X*scalarSchroderSolution + scalarSchroderSolution*scalarSchroderSolution := by
  let series := PowerSeries.map (Nat.castRingHom ℚ) PowerSeries.largeSchroderSeries
  have known : series = 1 + X*series + X*series^2 := by
    simpa only [series,map_add,map_mul,map_pow,map_one,map_X] using
      congrArg (PowerSeries.map (Nat.castRingHom ℚ))
        largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
  change X*series = X + X*(X*series) + (X*series)*(X*series)
  calc
    X*series = X*(1 + X*series + X*series^2) := congrArg (fun f : PowerSeries ℚ => X*f) known
    _ = X + X*(X*series) + (X*series)*(X*series) := by ring

/-- Math Workspace anchor: h-e95fe8b5a5578e6e (scalar_series_exists_unique). -/
theorem scalar_series_exists_unique :
    ∃! y : PowerSeries ℚ, coeff 0 y = 0 ∧ y = X + X*y + y*y :=
  ⟨scalarSchroderSolution,⟨scalarSchroderSolution_zero,scalarSchroderSolution_equation⟩,
    fun y hy => scalar_series_unique_aux y scalarSchroderSolution hy.1 scalarSchroderSolution_zero
      hy.2 scalarSchroderSolution_equation⟩

/-- Math Workspace anchor: h-e95fe8b5a5578e6e (scalar_series_first_four). -/
theorem scalar_series_first_four (y : PowerSeries ℚ) (zero : coeff 0 y = 0) (equation : y = X+X*y+y*y) :
    coeff 1 y = 1 ∧ coeff 2 y = 2 ∧ coeff 3 y = 6 ∧ coeff 4 y = 22 := by
  have same := scalar_series_unique_aux y scalarSchroderSolution zero scalarSchroderSolution_zero
    equation scalarSchroderSolution_equation
  rw [same]
  have coefficient (n : ℕ) : coeff (n+1) scalarSchroderSolution = (Nat.largeSchroder n : ℚ) := by
    simp [scalarSchroderSolution,coeff_succ_X_mul,coeff_map]
  have three : Nat.largeSchroder 3 = 22 := by
    change Nat.largeSchroder (2+1) = 22
    rw [Nat.largeSchroder_succ,← Finset.Iio_add_one_eq_Iic,Nat.Iio_eq_range]
    norm_num [Finset.sum_range_succ]
  rw [show 1 = 0+1 from rfl,show 2 = 1+1 from rfl,show 3 = 2+1 from rfl,show 4 = 3+1 from rfl]
  simp only [coefficient,Nat.largeSchroder_zero,Nat.largeSchroder_one,Nat.largeSchroder_two,three]
  norm_num

noncomputable def scalarSeriesResidual : Polynomial (PowerSeries ℚ) :=
  Polynomial.X - Polynomial.C X - Polynomial.C X * Polynomial.X - Polynomial.X^2

/-- Math Workspace anchor: h-e95fe8b5a5578e6e (scalar_series_residual_derivative). -/
theorem scalar_series_residual_derivative (y : PowerSeries ℚ) :
    scalarSeriesResidual.derivative.eval y = 1 - X - 2*y := by
  simp [scalarSeriesResidual,Polynomial.derivative_mul,one_add_one_eq_two]

/-- Math Workspace anchor: h-e95fe8b5a5578e6e (scalar_series_derivative_is_unit). -/
theorem scalar_series_derivative_is_unit (y : PowerSeries ℚ) (zero : coeff 0 y = 0) :
    IsUnit (scalarSeriesResidual.derivative.eval y) := by
  have constantZero : constantCoeff y = 0 := (coeff_zero_eq_constantCoeff_apply y).symm.trans zero
  rw [scalar_series_residual_derivative,isUnit_iff_constantCoeff]
  simp [constantZero]

/-- Math Workspace anchor: h-e95fe8b5a5578e6e (scalar_self_equation_not_unique). -/
theorem scalar_self_equation_not_unique : ¬ ∃! y : PowerSeries ℚ, coeff 0 y = 0 ∧ y = y := by
  rintro ⟨value,_,unique⟩
  have zeroChoice : (0 : PowerSeries ℚ) = value := unique 0 ⟨by simp,rfl⟩
  have xChoice : X = value := unique X ⟨by simp,rfl⟩
  have impossible := congrArg (coeff (R := ℚ) 1) (zeroChoice.trans xChoice.symm)
  simp at impossible

end MathLibrary.MathematicalComputerScience.ContextFree
