import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal

/-- The actual nonnegative radial integral on the open radius interval.
The substitution u = R²-r² keeps the improper endpoint in the measure
integral and gives the exact value R².

Math Workspace anchor: h-61377aa154e198ca
-/
theorem hemisphere_radial_integral {R : ℝ} (hR : 0 < R) :
    ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r*(R/Real.sqrt (R^2-r^2))) = ENNReal.ofReal (R^2) := by
  let f (r : ℝ) := R^2-r^2
  let g (u : ℝ) := ENNReal.ofReal (u^(-1/2 : ℝ))
  have hImage : f '' Ioo 0 R = Ioo 0 (R^2) := by
    ext u
    constructor
    · rintro ⟨r,hr,rfl⟩
      have hp := mul_pos (sub_pos.2 hr.2) (add_pos hR hr.1)
      have hs := sq_pos_of_pos hr.1
      exact ⟨by dsimp [f]; nlinarith only [hp], by dsimp [f]; linarith only [hs]⟩
    · intro hu
      have hPos : 0 < R^2-u := sub_pos.2 hu.2
      let r := Real.sqrt (R^2-u)
      have hr : 0 < r := Real.sqrt_pos.2 hPos
      have hrSq : r^2 = R^2-u := Real.sq_sqrt hPos.le
      have hLess : r < R := by
        by_contra! h
        have hProd := mul_nonneg (sub_nonneg.2 h) (add_nonneg hr.le hR.le)
        nlinarith only [hProd,hrSq,hu.1]
      exact ⟨r,⟨hr,hLess⟩,by dsimp [f]; linarith only [hrSq]⟩
  have hInj : InjOn f (Ioo 0 R) := by
    intro x hx y hy hEq
    have hProd : (x-y)*(x+y) = 0 := by
      dsimp [f] at hEq
      nlinarith only [hEq]
    exact sub_eq_zero.1 ((mul_eq_zero.mp hProd).resolve_right (add_pos hx.1 hy.1).ne')
  have hDeriv (r : ℝ) : HasDerivAt f (-2*r) r := by
    convert (hasDerivAt_const r (R^2)).sub ((hasDerivAt_id r).pow 2) using 1
    simp
  have hSub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun r _ => (hDeriv r).hasDerivWithinAt) hInj g
  rw [hImage] at hSub
  have hHalf : (∫⁻ u in Ioo 0 (R^2), g u) = ENNReal.ofReal (2*R) := by
    let a := R^2
    have ha : 0 ≤ a := sq_nonneg R
    have hExp : -1 < (-1/2 : ℝ) := by norm_num
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
      (intervalIntegral.intervalIntegrable_rpow' hExp (a := 0) (b := a))
    have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) a)] (fun u : ℝ => u^(-1/2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact Real.rpow_nonneg hu.1.le _
    change (∫⁻ u in Ioo 0 a, ENNReal.ofReal (u^(-1/2 : ℝ))) = _
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,← ofReal_integral_eq_lintegral_ofReal hi hn,
      ← intervalIntegral.integral_of_le ha,integral_rpow (Or.inl hExp)]
    rw [show (-1/2 : ℝ) + 1 = 1/2 by norm_num,
      Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0),sub_zero,← Real.sqrt_eq_rpow]
    change ENNReal.ofReal (Real.sqrt (R^2)/(1/2)) = _
    rw [Real.sqrt_sq_eq_abs,abs_of_pos hR]
    congr 1
    ring
  have hIntegrand (r : ℝ) (hr : r ∈ Ioo 0 R) :
      ENNReal.ofReal (r*(R/Real.sqrt (R^2-r^2))) =
        ENNReal.ofReal (R/2) * (ENNReal.ofReal |(-2 : ℝ)*r| * g (f r)) := by
    have hp := mul_pos (sub_pos.2 hr.2) (add_pos hR hr.1)
    have hPos : 0 < R^2-r^2 := by nlinarith only [hp]
    have hAbs : |(-2 : ℝ)*r| = 2*r := by
      rw [show (-2 : ℝ)*r = -(2*r) by ring,abs_neg,abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr.1.le)]
    have hPow : (R^2-r^2)^(-1/2 : ℝ) = (Real.sqrt (R^2-r^2))⁻¹ := by
      rw [show (-1/2 : ℝ) = -(1/2) by ring,Real.rpow_neg hPos.le,← Real.sqrt_eq_rpow]
    simp only [g,f,hAbs,hPow]
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr.1.le),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ R/2)]
    congr 1
    ring
  have hMeas : Measurable fun r : ℝ => ENNReal.ofReal |(-2 : ℝ)*r| * g (f r) := by
    dsimp [g,f]
    fun_prop
  calc
    _ = ∫⁻ r in Ioo 0 R, ENNReal.ofReal (R/2) * (ENNReal.ofReal |(-2 : ℝ)*r| * g (f r)) :=
      setLIntegral_congr_fun measurableSet_Ioo hIntegrand
    _ = ENNReal.ofReal (R/2) * (∫⁻ r in Ioo 0 R, ENNReal.ofReal |(-2 : ℝ)*r| * g (f r)) :=
      lintegral_const_mul _ hMeas
    _ = _ := by
      rw [← hSub,hHalf,← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ R/2)]
      congr 1
      ring

end MathLibrary.GeometricMeasureTheory
